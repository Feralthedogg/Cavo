use super::*;

pub(super) fn metadata(
    program: &Program,
    scopes: &mut types::RegionScopes<'_>,
) -> Result<(), InvariantError> {
    for (index, module) in program.modules.iter().enumerate() {
        for &id in &module.definitions {
            require(
                program
                    .definitions
                    .get(id.0 as usize)
                    .is_some_and(|definition| definition.module.0 as usize == index),
                "module contains an invalid definition ID",
            )?;
        }
    }
    let bodies: std::collections::HashSet<_> = program
        .functions
        .iter()
        .map(|function| function.definition)
        .collect();
    for (index, definition) in program.definitions.iter().enumerate() {
        if definition.c_variadic {
            require(
                definition.kind == DefinitionKind::Function
                    && definition.foreign_abi.as_deref() == Some("C")
                    && !bodies.contains(&DefId(index as u32))
                    && matches!(program.types.get(definition.ty), Ty::Function { parameters, .. } if !parameters.is_empty()),
                "variadic ABI metadata requires a bodyless C prototype with fixed parameters",
            )?;
        }
        declaration(program, definition, scopes)?;
    }
    for record in &program.records {
        record_metadata(program, record, scopes)?;
    }
    for enumeration in &program.enums {
        enum_metadata(program, enumeration)?;
    }
    Ok(())
}

fn declaration(
    program: &Program,
    definition: &Definition,
    scopes: &mut types::RegionScopes<'_>,
) -> Result<(), InvariantError> {
    body::const_origin(program, definition)?;
    require(
        definition.lifetime_parameters.len() <= 64,
        "definition exceeds the lifetime binder limit",
    )?;
    let mut lifetimes = std::collections::HashSet::new();
    require(
        definition
            .lifetime_parameters
            .iter()
            .all(|name| lifetimes.insert(name)),
        "duplicate lifetime binder",
    )?;
    require(
        (definition.module.0 as usize) < program.modules.len(),
        "definition has an invalid module ID",
    )?;
    require(
        definition.ty != TyId::ERROR && (definition.ty.0 as usize) < program.types.values().len(),
        "definition has an invalid type",
    )?;
    require(
        scopes.valid(definition.ty),
        "definition has an escaping bound region or invalid callable binder",
    )?;
    require(
        definition
            .generic_parameter_kinds
            .iter()
            .filter(|&&kind| kind == crate::types::GenericParamKind::Type)
            .count()
            == definition.type_parameter_count as usize,
        "generic kind and type-parameter dimensions differ",
    )?;
    for attribute in &definition.attributes {
        if let Some(id) = attribute.constant {
            require(
                program.types.active_const_term(id).is_some_and(|term| {
                    matches!(
                        program.types.get(term.ty),
                        Ty::Integer {
                            signed: false,
                            bits: 0
                        }
                    )
                }),
                "invalid attribute constant",
            )?;
        }
    }
    Ok(())
}

fn record_metadata(
    program: &Program,
    record: &Record,
    scopes: &mut types::RegionScopes<'_>,
) -> Result<(), InvariantError> {
    require(
        program
            .definitions
            .get(record.definition.0 as usize)
            .is_some_and(|definition| {
                matches!(
                    definition.kind,
                    DefinitionKind::Record | DefinitionKind::Union
                )
            }),
        "record has an invalid definition ID",
    )?;
    for field in &record.fields {
        require(
            field.ty != TyId::ERROR && (field.ty.0 as usize) < program.types.values().len(),
            "field has an invalid type",
        )?;
        require(scopes.valid(field.ty), "field has an escaping bound region")?;
    }
    if let Some(packed) = &record.bitfield {
        let [word] = record.fields.as_slice() else {
            return Err(InvariantError(
                "bitfield must store one backing word".into(),
            ));
        };
        require(record.parameters.is_empty(), "bitfield must be concrete")?;
        let mut offset = 0;
        for (field, range) in &packed.fields {
            require(
                range.offset == offset && range.valid(&program.types, word.ty, field.ty),
                "bitfield layout is invalid",
            )?;
            offset += range.width;
        }
    }
    Ok(())
}

fn enum_metadata(program: &Program, enumeration: &Enum) -> Result<(), InvariantError> {
    require(
        program
            .definitions
            .get(enumeration.definition.0 as usize)
            .is_some_and(|definition| definition.kind == DefinitionKind::Enum),
        "enum has an invalid definition ID",
    )?;
    require(
        enumeration.discriminants.len() == enumeration.variants.len()
            && enumeration.named_fields.len() == enumeration.variants.len(),
        "enum discriminant dimensions do not match",
    )?;
    for (index, (&variant, discriminant)) in enumeration
        .variants
        .iter()
        .zip(&enumeration.discriminants)
        .enumerate()
    {
        require(
            program
                .definitions
                .get(variant.0 as usize)
                .is_some_and(|definition| {
                    matches!(definition.kind, DefinitionKind::Variant { parent, index: ordinal }
                if parent == enumeration.definition && ordinal as usize == index)
                }),
            "enum has an invalid variant ID",
        )?;
        if let Some(names) = &enumeration.named_fields[index] {
            named_payload(program, variant, names)?;
        }
        require(
            program
                .types
                .active_const_term(*discriminant)
                .is_some_and(|term| {
                    matches!(
                        program.types.get(term.ty),
                        Ty::Integer {
                            signed: false,
                            bits: 0
                        }
                    )
                }),
            "enum discriminant is not a valid usize term",
        )?;
    }
    Ok(())
}

fn named_payload(
    program: &Program,
    variant: DefId,
    names: &[Symbol],
) -> Result<(), InvariantError> {
    let Ty::Function { parameters, .. } = program.types.get(program.definitions[variant].ty) else {
        return require(false, "named payload has no constructor signature");
    };
    let unique: std::collections::HashSet<_> = names.iter().copied().collect();
    require(
        parameters.len() == names.len() && unique.len() == names.len(),
        "named payload labels differ from the constructor parameters",
    )
}
