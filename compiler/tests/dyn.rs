use cavo_compiler::{Compilation, hir, mir, types::Ty};
#[allow(dead_code)]
#[path = "support/sync_native.rs"]
mod native_support;

fn compilation(source: &str) -> Compilation {
    let mut compilation = Compilation::default();
    let file = compilation.sources.add("dyn.cavo", source.into()).unwrap();
    compilation.parse(file);
    compilation
}

fn typed(source: &str) -> (Compilation, hir::Program) {
    let mut compilation = compilation(source);
    let program = compilation
        .check_types()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    (compilation, program)
}

#[test]
fn dyn_conversion_records_the_concrete_method_and_declared_signature() {
    let (_, program) = typed(
        "trait Measure { i32 measure(&self); }
         struct Counter { i32 value; }
         impl Measure for Counter { i32 measure(&self) { return self.value; } }
         i32 read(&dyn Measure value) { return value.measure(); }
         i32 f() { Counter value = Counter { value: 7 }; return read(&value); }",
    );
    assert_eq!(program.vtables.len(), 1);
    let table = &program.vtables[0];
    assert!(matches!(
        program.types.get(table.concrete),
        Ty::Named { .. }
    ));
    assert_eq!(table.slots.len(), 1);
    let slot = &table.slots[0];
    assert_ne!(slot.declaration, slot.implementation);
    assert!(
        program
            .functions
            .iter()
            .any(|function| function.definition == slot.implementation)
    );
    assert!(matches!(
        program.types.get(slot.signature),
        Ty::Function { .. }
    ));
}

#[test]
fn dynamic_calls_are_explicit_mir_operations_and_reborrow_mutable_receivers() {
    let mut compilation = compilation(
        "trait Change { void change(&mut self); }
         struct Counter { i32 value; }
         impl Change for Counter { void change(&mut self) { self.value += 1; } }
         void update(&mut dyn Change value) { value.change(); value.change(); }
         void f() { Counter value = Counter { value: 0 }; update(&mut value); }",
    );
    let (_, program) = compilation
        .check_mir()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    let calls = program
        .functions
        .iter()
        .flat_map(|body| &body.blocks)
        .filter(|block| matches!(block.terminator, mir::Terminator::DynCall { .. }))
        .count();
    assert_eq!(calls, 2);
    assert!(
        program
            .functions
            .iter()
            .flat_map(|body| &body.blocks)
            .flat_map(|block| &block.statements)
            .any(|statement| {
                matches!(
                    statement.kind,
                    mir::StatementKind::Assign {
                        value: mir::Rvalue::DynCoerce { .. },
                        ..
                    }
                )
            })
    );
}

#[test]
fn non_object_safe_traits_are_rejected_even_without_a_concrete_conversion() {
    for method in [
        "T identity<T>(&self, T value);",
        "Self duplicate(&self);",
        "&Self duplicate(&self);",
        "i32 compare(&self, &Self other);",
        "i32 consume(move self);",
        "i32 static_method();",
    ] {
        let mut compilation = compilation(&format!(
            "trait Bad {{ {method} }} void use(&dyn Bad value) {{}}",
        ));
        assert!(compilation.check_types().is_none(), "accepted {method}");
        assert!(
            compilation.diagnostics.iter().any(|diagnostic| {
                diagnostic.code.starts_with("E-TRAIT") && diagnostic.message.contains("dyn")
            }),
            "{:#?}",
            compilation.diagnostics
        );
    }
}

#[test]
fn dyn_conversion_requires_an_actual_matching_implementation() {
    let mut compilation = compilation(
        "trait Measure { i32 measure(&self); }
         struct Counter { i32 value; }
         void use(&dyn Measure value) {}
         void f() { Counter value = Counter { value: 0 }; use(&value); }",
    );
    assert!(compilation.check_types().is_none());
    assert!(
        compilation.diagnostics.iter().any(|diagnostic| {
            diagnostic.code.starts_with("E-TRAIT") && diagnostic.message.contains("implementation")
        }),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn dyn_signatures_are_resolved_independently_of_source_declaration_order() {
    let (_, program) = typed(
        "i32 read(&dyn Measure value) { return value.measure(); }
         trait Measure { i32 measure(&self); }
         struct Counter { i32 value; }
         impl Measure for Counter { i32 measure(&self) { return self.value; } }
         i32 f() { Counter value = Counter { value: 7 }; return read(&value); }",
    );
    assert_eq!(program.vtables.len(), 1);
}

#[test]
fn dyn_methods_preserve_method_lifetime_binders() {
    let (_, program) = typed(
        "trait View { &'a i32 view<'a>(&'a  self); }
         struct Store { i32 value; }
         impl View for Store { &'a i32 view<'a>(&'a  self) { return &self.value; } }
         i32 f() { Store value = Store { value: 8 }; &dyn View view = &value; return *view.view(); }",
    );
    assert_eq!(program.vtables.len(), 1);
    assert_eq!(program.vtables[0].slots.len(), 1);
}

#[test]
fn supertrait_dispatch_retains_every_declared_slot() {
    let (_, program) = typed(
        "trait Base { i32 base(&self); }
         trait Derived: Base { i32 derived(&self); }
         struct Value { i32 number; }
         impl Base for Value { i32 base(&self) { return self.number; } }
         impl Derived for Value { i32 derived(&self) { return self.number + 1; } }
         i32 read(&dyn Derived value) { return value.base() + value.derived(); }
         i32 f() { Value value = Value { number: 3 }; return read(&value); }",
    );
    assert_eq!(program.vtables[0].slots.len(), 2);
}

#[test]
fn vtable_mutations_cannot_replace_the_implementation_witness() {
    let (_, mut program) = typed(
        "trait Read { i32 read(&self); }
         struct Value { i32 number; }
         impl Read for Value { i32 read(&self) { return self.number; } }
         i32 unrelated(&Value value) { return 0; }
         void f(&Value value) { &dyn Read object = value; }",
    );
    let unrelated = program
        .functions
        .iter()
        .find(|function| {
            !program
                .implementations
                .iter()
                .flat_map(|implementation| &implementation.methods)
                .any(|method| method.implementation == function.definition)
                && function.parameters.len() == 1
                && function.result != cavo_compiler::types::TyId::VOID
        })
        .unwrap()
        .definition;
    program.vtables[0].slots[0].implementation = unrelated;
    assert!(program.validate().is_err());
}

#[test]
fn boxed_dynamic_values_dispatch_inherited_methods_and_drop_the_concrete_payload() {
    let source = r#"
        import std::sync;
        import std::sync::atomic;

        trait Base: Send + Sync { @effects() @bounded i32 base(&self); }
        trait Gauge: Base {
            @effects() @bounded i32 measure(&self);
            @effects(write_memory) @bounded void advance(&mut self);
        }
        struct Meter { i32 value; sync::Arc<atomic::Atomic<i32>> releases; }
        impl Base for Meter { @effects() @bounded i32 base(&self) { return 10; } }
        impl Gauge for Meter {
            @effects() @bounded i32 measure(&self) { return self.value; }
            @effects(write_memory) @bounded void advance(&mut self) { self.value += 1; }
        }
        impl Drop for Meter {
            @effects(write_memory) @bounded void drop(&mut self) {
                self.releases.get().fetch_add(1, atomic::Ordering::Relaxed);
            }
        }
        struct Plain { i32 value; }
        impl Base for Plain { @effects() @bounded i32 base(&self) { return 20; } }
        impl Gauge for Plain {
            @effects() @bounded i32 measure(&self) { return self.value; }
            @effects(write_memory) @bounded void advance(&mut self) { self.value += 2; }
        }

        i32 exercise(Box<dyn Gauge> value) {
            value.get_mut().advance();
            return value.get().base() + value.get().measure();
        }
        Result<i32, AllocError> run() {
            auto releases = sync::Arc::new(atomic::Atomic::new(0i32))?;
            i32 first;
            {
                auto concrete = Box::new(Meter { value: 3, releases: releases.clone() })?;
                Box<dyn Gauge> erased = move concrete;
                first = exercise(move erased);
            }
            if (releases.get().load(atomic::Ordering::Relaxed) != 1) {
                return Result::Ok(2);
            }
            auto plain = Box::new(Plain { value: 4 })?;
            return Result::Ok(first + exercise(move plain) - 40);
        }
        i32 main() {
            return match (run()) { Result::Ok(status) => status, Result::Err(_) => 1 };
        }
    "#;
    for optimization in [
        cavo_compiler::native::Optimization::O0,
        cavo_compiler::native::Optimization::O2,
    ] {
        let image = native_support::Image::new();
        if image.build(source, optimization) {
            image.run();
        }
    }
}

#[test]
fn boxed_dynamic_erasure_preserves_payload_borrows_and_rejects_unsized_take() {
    for (source, code) in [
        (
            "trait Read { i32 read(&self); }
             struct Borrowed<'a> { &'a i32 value; }
             impl<'a> Read for Borrowed<'a> { i32 read(&self) { return *self.value; } }
             Box<dyn Read> invalid<'a>(Box<Borrowed<'a>> value) { return move value; }",
            "E-TRAIT-OBJECT",
        ),
        (
            "trait Read { i32 read(&self); }
             void invalid(Box<dyn Read> value) { auto unsized = value.into_inner(); }",
            "E-TYPE-SIZED",
        ),
        (
            "trait Read { i32 read(&self); }
             i32 invalid(Box<dyn Read> value) {
                 auto borrowed = value.get();
                 auto moved = move value;
                 return borrowed.read();
             }",
            "E-BORROW",
        ),
    ] {
        let mut compilation = native_support::source(source);
        assert!(compilation.check_mir().is_none(), "accepted {source}");
        assert!(
            compilation
                .diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code.starts_with(code)),
            "{}",
            native_support::diagnostic(&compilation)
        );
    }
}
