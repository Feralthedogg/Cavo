const { spawn } = require('node:child_process');
const path = require('node:path');
const vscode = require('vscode');

const manifestName = 'Cavo.toml';

function registerTests(context, watcher, compilerCommand) {
    const controller = vscode.tests.createTestController('cavo.projects', 'Cavo');
    const active = new Set();
    const refresh = () => discover(controller);
    const run = (request, token) => runProjects(controller, compilerCommand, active, request, token);
    controller.refreshHandler = refresh;
    controller.resolveHandler = item => item ? undefined : refresh();
    controller.createRunProfile('Run', vscode.TestRunProfileKind.Run, run, true);
    context.subscriptions.push(
        controller,
        { dispose: () => { for (const run of active) { run.abort(); } } },
        watcher.onDidCreate(uri => projectChanged(uri, refresh)),
        watcher.onDidDelete(uri => projectChanged(uri, refresh)),
        vscode.commands.registerCommand('cavo.runTests', async () => {
            await refresh();
            const project = await selectProject(controller, vscode.window.activeTextEditor?.document.uri);
            return project ? run(new vscode.TestRunRequest([project])) : false;
        }),
    );
}

function projectChanged(uri, refresh) {
    if (path.basename(uri.fsPath) === manifestName) {
        // A discovery triggered by VS Code's Testing view awaits the same call.
        void refresh();
    }
}

async function discover(controller) {
    const manifests = await vscode.workspace.findFiles('**/Cavo.toml', '**/{target,node_modules,.git}/**', 256);
    const projects = manifests.filter(uri => uri.scheme === 'file').map(uri => {
        const label = vscode.workspace.asRelativePath(uri, true).replace(/[/\\]?Cavo\.toml$/, '');
        return controller.createTestItem(uri.toString(), label || path.basename(path.dirname(uri.fsPath)), uri);
    });
    controller.items.replace(projects);
}

function projects(controller) {
    const items = [];
    controller.items.forEach(item => items.push(item));
    return items;
}

async function selectProject(controller, document) {
    const items = projects(controller);
    const enclosing = items.filter(item => {
        const relative = document?.scheme === 'file'
            ? path.relative(path.dirname(item.uri.fsPath), document.fsPath) : '..';
        return relative !== '..' && !relative.startsWith(`..${path.sep}`) && !path.isAbsolute(relative);
    }).sort((a, b) => b.uri.fsPath.length - a.uri.fsPath.length);
    if (enclosing.length || items.length === 1) {
        return enclosing[0] ?? items[0];
    }
    if (!items.length) {
        void vscode.window.showInformationMessage('Open a folder containing a Cavo.toml to run Cavo tests.');
        return undefined;
    }
    return (await vscode.window.showQuickPick(items.map(item => ({ label: item.label, item })),
        { placeHolder: 'Select a Cavo project to test' }))?.item;
}

async function runProjects(controller, compilerCommand, active, request, token) {
    const run = controller.createTestRun(request);
    const abort = new AbortController();
    active.add(abort);
    const cancellation = (token ?? run.token).onCancellationRequested(() => abort.abort());
    if ((token ?? run.token).isCancellationRequested) { abort.abort(); }
    const excluded = new Set(request.exclude?.map(item => item.id));
    const items = (request.include ?? projects(controller)).filter(item => !excluded.has(item.id));
    try {
        let success = true;
        for (const item of items) {
            success = await runProject(run, item, compilerCommand(), abort.signal) && success;
        }
        return success;
    } finally {
        cancellation.dispose();
        active.delete(abort);
        run.end();
    }
}

async function runProject(run, item, executable, signal) {
    if (signal.aborted) {
        run.skipped(item);
        return false;
    }
    run.started(item);
    const started = Date.now();
    const { code, error } = await launchTests(executable, item.uri.fsPath, signal,
        chunk => run.appendOutput(chunk.replace(/\r?\n/g, '\r\n'), undefined, item));
    const duration = Date.now() - started;
    if (signal.aborted) {
        run.skipped(item);
    } else if (code === 0) {
        run.passed(item, duration);
        return true;
    } else {
        const message = new vscode.TestMessage(error ?? `cavoite test exited with status ${code}`);
        run.failed(item, message, duration);
    }
    return false;
}

function launchTests(executable, manifest, signal, output) {
    return new Promise(resolve => {
        const group = process.platform !== 'win32';
        const child = spawn(executable, ['test', '--manifest-path', manifest], {
            cwd: path.dirname(manifest), shell: false, detached: group, windowsHide: true,
            stdio: ['ignore', 'pipe', 'pipe'],
        });
        let error;
        let escalation;
        const cancel = () => {
            terminate(child, group, 'SIGTERM');
            escalation = setTimeout(() => terminate(child, group, 'SIGKILL'), 1000);
            escalation.unref();
        };
        signal.addEventListener('abort', cancel, { once: true });
        if (signal.aborted) { cancel(); }
        child.stdout.setEncoding('utf8').on('data', output);
        child.stderr.setEncoding('utf8').on('data', output);
        child.once('error', problem => { error = problem.message; });
        child.once('close', code => {
            clearTimeout(escalation);
            signal.removeEventListener('abort', cancel);
            resolve({ code, error });
        });
    });
}

function terminate(child, group, signal) {
    if (!child.pid) { return; }
    try {
        if (group) { process.kill(-child.pid, signal); }
        else { child.kill(signal); }
    } catch (error) {
        if (error.code !== 'ESRCH') { console.warn('Cavo test cancellation:', error.message); }
    }
}

module.exports = { registerTests };
