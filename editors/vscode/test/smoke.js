const assert = require('node:assert/strict');
const fs = require('node:fs/promises');
const path = require('node:path');
const { setTimeout: delay } = require('node:timers/promises');
const vscode = require('vscode');

const library = 'module math;\n@effects(pure, bounded) pub i32 value() { return 7; }\n';

async function fixture() {
    const folder = vscode.workspace.workspaceFolders?.[0]?.uri.fsPath;
    assert.ok(folder && folder === process.env.CAVO_VSCODE_SMOKE_ROOT, 'Open the isolated test workspace');
    const prepared = process.env.CAVO_VSCODE_SMOKE_FIXTURE;
    const root = prepared ? path.join(folder, prepared) : await fs.mkdtemp(path.join(folder, 'Cavo package '));
    if (!prepared) {
        await writeFixture(root);
    }
    return {
        main: vscode.Uri.file(path.join(root, 'app/src/main.cavo')),
        dependency: vscode.Uri.file(path.join(root, 'lib/src/math.cavo')),
        test: vscode.Uri.file(path.join(root, 'app/tests/pass.cavo')),
    };
}

async function writeFixture(root) {
    const files = {
        'app/Cavo.toml': '[package]\nname = "app"\nversion = "0.1.0"\n[dependencies]\ndep = { path = "../lib" }\n',
        'app/src/main.cavo': 'module app; import dep::math;\ni32 main() { /* 🐈 */ return math::value(); }\n',
        'app/tests/pass.cavo': 'i32 main() { return 0; }\n',
        'lib/Cavo.toml': '[package]\nname = "lib"\nversion = "0.1.0"\n',
        'lib/src/math.cavo': library,
    };
    for (const [name, text] of Object.entries(files)) {
        const file = path.join(root, name);
        await fs.mkdir(path.dirname(file), { recursive: true });
        await fs.writeFile(file, text);
    }
}

async function eventually(description, read, matches) {
    const deadline = Date.now() + 20_000;
    let value;
    do {
        value = await read();
        if (matches(value)) {
            return value;
        }
        await delay(100);
    } while (Date.now() < deadline);
    assert.fail(`${description}: ${JSON.stringify(value)}`);
}

function definitionAt(dependency, line) {
    return definitions => definitions?.some(definition => {
        const uri = definition.targetUri ?? definition.uri;
        const range = definition.targetSelectionRange ?? definition.range;
        return uri.fsPath === dependency.fsPath && range.start.line === line;
    });
}

async function checkNavigation(document, dependency, position) {
    const query = name => vscode.commands.executeCommand(`vscode.execute${name}Provider`, document.uri, position);
    await eventually('Initial cross-package definition', () => query('Definition'), definitionAt(dependency, 1));
    const hover = await query('Hover');
    const hoverText = hover.flatMap(item => item.contents)
        .map(content => typeof content === 'string' ? content : content.value).join('\n').replaceAll('&nbsp;', ' ');
    assert.match(hoverText, /Declared effects/);
    const references = await query('Reference');
    assert.ok(references.some(location => location.uri.fsPath === document.uri.fsPath));
    const completion = await vscode.commands.executeCommand(
        'vscode.executeCompletionItemProvider', document.uri, position.translate(0, 2),
    );
    assert.ok(completion.items.some(item => {
        const label = typeof item.label === 'string' ? item.label : item.label.label;
        return label === 'value' && item.kind === vscode.CompletionItemKind.Function;
    }));

    await fs.writeFile(dependency.fsPath, `\n\n${library}`);
    await eventually('Definition after an unopened dependency changes on disk', () => query('Definition'), definitionAt(dependency, 3));

    const opened = await vscode.workspace.openTextDocument(dependency);
    const unsaved = new vscode.WorkspaceEdit();
    unsaved.insert(opened.uri, new vscode.Position(0, 0), '\n');
    assert.ok(await vscode.workspace.applyEdit(unsaved));
    await eventually('Definition after a dependency changes in memory', () => query('Definition'), definitionAt(dependency, 4));
    console.log('PASS completion, UTF-16 navigation, hover, references and disk/unsaved dependency updates');
}

async function checkQuickFix() {
    const document = await vscode.workspace.openTextDocument({
        language: 'cavo',
        content: 'struct Item { i32 value; }\nItem take(Item data) { /* 🐈 */ return data; }\n',
    });
    const diagnostics = () => vscode.languages.getDiagnostics(document.uri);
    const diagnostic = (await eventually('Move diagnostic for an untitled document', diagnostics,
        entries => entries.some(entry => entry.code === 'E-MOVE-EXPLICIT')))
        .find(entry => entry.code === 'E-MOVE-EXPLICIT');
    const actions = await vscode.commands.executeCommand(
        'vscode.executeCodeActionProvider', document.uri, diagnostic.range, 'quickfix',
    );
    const fix = actions?.find(action => action.edit && action.title.includes('move'));
    assert.ok(fix?.edit, 'Compiler-provided move quick fix');
    assert.ok(await vscode.workspace.applyEdit(fix.edit));
    assert.match(document.getText(), /return move data/);
    await eventually('Diagnostic clears after the quick fix', diagnostics, entries => entries.length === 0);

    const hints = await vscode.commands.executeCommand(
        'vscode.executeInlayHintProvider', document.uri, new vscode.Range(0, 0, 2, 0),
    );
    assert.ok(hints?.some(hint => hint.label === 'move'));
    assert.ok(hints.some(hint => typeof hint.label === 'string' && hint.label.includes('effect(')));
    console.log('PASS diagnostics, applied move quick fix and ownership/effect inlay hints');
}

async function checkRestart(document, dependency, position) {
    const config = vscode.workspace.getConfiguration('cavo');
    const executable = config.inspect('server.path').globalValue;
    assert.equal(executable, process.env.CAVO_VSCODE_SMOKE_CAVOITE, 'Use the isolated test profile');
    const read = () => vscode.commands.executeCommand('vscode.executeDefinitionProvider', document.uri, position);
    try {
        await config.update('server.path', `${executable}-missing`, vscode.ConfigurationTarget.Global);
        await eventually('Provider removed when the configured binary is missing', read, definitions => !definitions?.length);
    } finally {
        await config.update('server.path', executable, vscode.ConfigurationTarget.Global);
    }
    await eventually('Provider recovers after the configured path is restored', read, definitionAt(dependency, 4));
    await vscode.commands.executeCommand('cavo.restartLanguageServer');
    await eventually('Provider recovers after the restart command', read, definitionAt(dependency, 4));
    console.log('PASS missing executable recovery, path changes and manual restart');
}

function point(document, text, after = 0) {
    const offset = document.getText().indexOf(text);
    assert.notEqual(offset, -1, text);
    return document.positionAt(offset + after);
}

function itemLabel(item) {
    return typeof item.label === 'string' ? item.label : item.label.label;
}

async function checkRename(document, dependency, position) {
    const edit = await vscode.commands.executeCommand(
        'vscode.executeDocumentRenameProvider', document.uri, position, 'read_value',
    );
    assert.ok(edit, 'F2 rename must return a workspace edit');
    assert.ok(edit.entries().some(([uri]) => uri.fsPath === dependency.fsPath));
    assert.ok(edit.entries().some(([uri]) => uri.fsPath === document.uri.fsPath));
    assert.ok(await vscode.workspace.applyEdit(edit));
    assert.match(document.getText(), /math::read_value\(\)/);
    console.log('PASS F2 provider applies a cross-package workspace edit');
}

async function checkTodoCompletion() {
    const root = vscode.workspace.workspaceFolders[0].uri.fsPath;
    const document = await vscode.workspace.openTextDocument(path.join(root, 'todo-api/main.cavo'));
    await vscode.window.showTextDocument(document);
    const uri = document.uri;
    const call = 'app.store.scan(TODO_PREFIX, ';
    const signature = await eventually('Todo-api method signature', () =>
        vscode.commands.executeCommand('vscode.executeSignatureHelpProvider', uri, point(document, call, call.length)),
    help => help?.signatures?.some(signature => signature.label.includes('usize limit')));
    assert.equal(signature.activeParameter, 1);
    const edits = new vscode.WorkspaceEdit();
    const from = point(document, 'app.store.stats()', 'app.store.'.length);
    edits.delete(uri, new vscode.Range(from, from.translate(0, 'stats()'.length)));
    assert.ok(await vscode.workspace.applyEdit(edits));
    const completion = await eventually('Todo-api store completion on unfinished member access', () =>
        vscode.commands.executeCommand('vscode.executeCompletionItemProvider', uri, from, '.'),
    result => result?.items?.some(item => itemLabel(item) === 'scan'));
    assert.ok(completion.items.some(item => itemLabel(item) === 'stats'));
    assert.ok(completion.items.some(item => itemLabel(item) === 'create_todo'));
    assert.ok(!completion.items.some(item => itemLabel(item) === 'serve_with_signals'));
    await eventually('Todo-api definition through a parse error', () =>
        vscode.commands.executeCommand('vscode.executeDefinitionProvider', uri,
            point(document, 'Endpoint::List => handle_list(', 'Endpoint::List => '.length)),
    definitionAt(uri, point(document, 'handle_list(').line));
    console.log('PASS todo-api typed store completion, active argument and navigation during a parse error');
}

async function checkImportsAndSymbols() {
    const document = await vscode.workspace.openTextDocument({
        language: 'cavo',
        content: 'f64 compute() { return sqr(9.0); }\n',
    });
    await vscode.window.showTextDocument(document);
    const uri = document.uri;
    const completion = await eventually('Import completion', () =>
        vscode.commands.executeCommand('vscode.executeCompletionItemProvider', uri, point(document, 'sqr', 3)),
    result => result?.items?.some(item => itemLabel(item) === 'math::sqrt'));
    const candidate = completion.items.find(item => itemLabel(item) === 'math::sqrt');
    assert.ok(candidate.additionalTextEdits?.length);
    const edit = new vscode.WorkspaceEdit();
    const replacement = candidate.range instanceof vscode.Range ? candidate.range : candidate.range.replacing;
    edit.set(uri, [...candidate.additionalTextEdits, vscode.TextEdit.replace(replacement, candidate.insertText)]);
    assert.ok(await vscode.workspace.applyEdit(edit));
    assert.match(document.getText(), /import std::math;\n.*math::sqrt\(9\.0\)/s);
    await eventually('Auto-import resolves without diagnostics', () => vscode.languages.getDiagnostics(uri), entries => entries.length === 0);
    const outline = await vscode.commands.executeCommand('vscode.executeDocumentSymbolProvider', uri);
    assert.ok(outline.some(symbol => symbol.name === 'compute'));
    await eventually('Workspace symbols in the active Cavo document', () =>
        vscode.commands.executeCommand('vscode.executeWorkspaceSymbolProvider', 'compu'),
    symbols => symbols?.some(symbol => symbol.name === 'compute'));
    await checkStandardSource(document);
    console.log('PASS auto-import edit, document and workspace symbols, bundled source navigation');
}

async function checkStandardSource(document) {
    const definitions = await vscode.commands.executeCommand(
        'vscode.executeDefinitionProvider', document.uri, point(document, 'sqrt'),
    );
    const uri = definitions?.[0]?.targetUri ?? definitions?.[0]?.uri;
    assert.equal(uri?.scheme, 'cavo-stdlib');
    const standard = await vscode.workspace.openTextDocument(uri);
    assert.match(standard.getText(), /sqrt\(/);
    assert.equal(standard.languageId, 'cavo');
}

async function checkSemanticFormatting() {
    const document = await vscode.workspace.openTextDocument({
        language: 'cavo',
        content: 'i32 average(i32 left, i32 right) {\nreturn (left + right) / 2;\n}\n',
    });
    const legend = await eventually('Registered semantic token legend', () =>
        vscode.commands.executeCommand('vscode.provideDocumentSemanticTokensLegend', document.uri),
    value => value?.tokenTypes?.includes('parameter'));
    const tokens = await vscode.commands.executeCommand('vscode.provideDocumentSemanticTokens', document.uri);
    const param = legend.tokenTypes.indexOf('parameter');
    assert.ok(tokens.data.some((value, index) => index % 5 === 3 && value === param));
    await vscode.window.showTextDocument(document);
    await vscode.commands.executeCommand('editor.action.formatDocument');
    assert.match(document.getText(), /\n    return \(left \+ right\)/);
    console.log('PASS VS Code semantic tokens and Format Document');
}

async function checkDeferredDiagnostics() {
    const document = await vscode.workspace.openTextDocument({
        language: 'cavo',
        content: 'u64 neutral() { return 0; }\n'
            + 'u64 clock() { return std::time::Instant::now().as_nanos(); }\n'
            + 'u64 value() { return neutral(); }\n'
            + '@pure u64 other() { return value(); }\n',
    });
    await vscode.window.showTextDocument(document);
    const uri = document.uri;
    await eventually('Valid document is indexed', () =>
        vscode.commands.executeCommand('vscode.executeDefinitionProvider', uri, point(document, 'return value', 7)),
    definitionAt(uri, 2));
    await replaceText(document, 'return neutral();', 'return clock();');
    const definitions = await vscode.commands.executeCommand(
        'vscode.executeDefinitionProvider', uri, point(document, 'return value', 7),
    );
    assert.ok(definitionAt(uri, 2)(definitions));
    await eventually('Deferred MIR effect diagnostic on the unchanged caller', () => vscode.languages.getDiagnostics(uri),
        entries => entries.some(entry => entry.range.start.line === 3 && String(entry.code).startsWith('E-EFFECT')));
    const trace = process.env.CAVO_VSCODE_SMOKE_TRACE;
    const traceOffset = trace ? (await fs.readFile(trace, 'utf8')).length : 0;
    await replaceText(document, 'return clock();', 'return neutral(); /* current */');
    if (trace) {
        await eventually('The new revision finishes with cached MIR', async () =>
            (await fs.readFile(trace, 'utf8')).slice(traceOffset),
        text => /mir-cache state=hit\b[\s\S]*idle-finish revision=\d+ published=true/.test(text));
    }
    await eventually('Caller diagnostic clears after a subsequent edit', () => vscode.languages.getDiagnostics(uri),
        entries => entries.length === 0);
    console.log('PASS deferred MIR updates the unchanged caller while navigation stays available');
}

async function checkIncrementalContractsAndTasks() {
    await checkCallerDiagnostic({
        source: `import std::ptr;
import std::time;
void quiet() {}
void impure() { time::Instant::now(); }
void leaf() { while (false) {} quiet(); }
i32 caller() {
    i32 value = 7;
    auto address = ptr::as_ptr(&value);
    leaf();
    contract { return ptr::read(address); }
}
`,
        before: 'while (false) {} quiet();', after: 'while (false) {} impure();',
        code: 'E-CONTRACT-003', stage: 'contract_checks=2', label: 'raw-memory contract',
    });
    await checkCallerDiagnostic({
        source: `import std::time;
import std::sync;
void quiet() {}
void sleeping() { time::sleep_until(time::Deadline::at(time::Instant::now())); }
void leaf() { while (false) {} quiet(); }
void activate_tasks() { scope {} }
i32 caller(&sync::Mutex<i32> gate) {
    auto held = gate.lock();
    leaf();
    return *held.get();
}
`,
        before: 'while (false) {} quiet();', after: 'while (false) {} sleeping();',
        code: 'E-TASK-LIVE', stage: 'task_checks=2', label: 'task frame',
    });
}

async function checkCallerDiagnostic({ source, before, after, code, stage, label }) {
    const document = await vscode.workspace.openTextDocument({ language: 'cavo', content: source });
    await vscode.window.showTextDocument(document);
    const { uri } = document;
    await eventually(`${label} fixture is indexed`, () =>
        vscode.commands.executeCommand('vscode.executeDefinitionProvider', uri, point(document, 'quiet();')),
    definitionAt(uri, point(document, 'void quiet').line));
    await replaceText(document, before, after);
    await eventually(`${label} diagnostic reaches the unchanged caller`, () => vscode.languages.getDiagnostics(uri),
        entries => entries.some(entry => entry.code === code && entry.range.start.line > point(document, 'i32 caller').line));

    const trace = process.env.CAVO_VSCODE_SMOKE_TRACE;
    const offset = trace ? (await fs.readFile(trace, 'utf8')).length : 0;
    await replaceText(document, after, `${before} /* restored */`);
    if (trace) {
        await eventually(`${label} correction completes incrementally`, async () =>
            (await fs.readFile(trace, 'utf8')).slice(offset),
        text => /lowered=1 validated=1\b/.test(text) && text.includes(stage)
            && /idle-finish revision=\d+ published=true/.test(text));
    }
    await eventually(`${label} diagnostic clears`, () => vscode.languages.getDiagnostics(uri), entries => entries.length === 0);
    console.log(`PASS deferred ${label} diagnostics update the unchanged caller and clear on the next revision`);
}

async function replaceText(document, before, after) {
    const start = point(document, before);
    const edit = new vscode.WorkspaceEdit();
    edit.replace(document.uri, new vscode.Range(start, start.translate(0, before.length)), after);
    assert.ok(await vscode.workspace.applyEdit(edit));
}

async function checkProjectTests(document, test) {
    await vscode.window.showTextDocument(document);
    assert.equal(await vscode.commands.executeCommand('cavo.runTests'), true);
    await fs.writeFile(test.fsPath, 'i32 main() { return 9; }\n');
    try {
        assert.equal(await vscode.commands.executeCommand('cavo.runTests'), false);
    } finally {
        await fs.writeFile(test.fsPath, 'i32 main() { return 0; }\n');
    }
    console.log('PASS VS Code Testing runs real Cavo package tests and propagates failures');
}

async function run() {
    const { main, dependency, test } = await fixture();
    if (process.env.CAVO_VSCODE_SMOKE_RESTRICTED !== '1') {
        await checkDeferredDiagnostics();
        await checkIncrementalContractsAndTasks();
    }
    const document = await vscode.workspace.openTextDocument(main);
    await vscode.window.showTextDocument(document);
    const position = new vscode.Position(1, document.lineAt(1).text.indexOf('value'));
    if (process.env.CAVO_VSCODE_SMOKE_RESTRICTED === '1') {
        assert.equal(vscode.workspace.isTrusted, false);
        const definitions = await vscode.commands.executeCommand('vscode.executeDefinitionProvider', document.uri, position);
        assert.ok(!definitions?.length);
        assert.notEqual(vscode.extensions.getExtension('feralthedogg.cavo')?.isActive, true);
        console.log('PASS restricted mode leaves the language server inactive');
        return;
    }

    assert.equal(document.languageId, 'cavo');

    await checkNavigation(document, dependency, position);
    await checkQuickFix();
    await checkRename(document, dependency, position);
    await checkRestart(document, dependency, position);
    await checkTodoCompletion();
    await checkImportsAndSymbols();
    await checkSemanticFormatting();
    await checkProjectTests(document, test);
}

module.exports = { run };
