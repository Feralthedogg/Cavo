const vscode = require('vscode');
const { LanguageClient } = require('vscode-languageclient/node');
const { registerTests } = require('./tests');

const restartCommand = 'cavo.restartLanguageServer';
let server;

function activate(context) {
    const output = vscode.window.createOutputChannel('Cavo Language Server', { log: true });
    const watcher = vscode.workspace.createFileSystemWatcher('**/{*.cavo,Cavo.toml,Cavo.lock}');
    const session = new LanguageServer(output, watcher);
    server = session;
    registerTests(context, watcher, compilerCommand);

    context.subscriptions.push(
        vscode.commands.registerCommand(restartCommand, () => session.restart()),
        vscode.workspace.registerTextDocumentContentProvider('cavo-stdlib', {
            provideTextDocumentContent: (uri, token) => session.standardSource(uri, token),
        }),
        vscode.workspace.onDidChangeConfiguration(event => {
            if (event.affectsConfiguration('cavo.server.path')) {
                void session.restart();
            }
        }),
    );
    void session.restart();
}

function compilerCommand() {
    const configured = vscode.workspace.getConfiguration('cavo').get('server.path', 'cavoite');
    return (typeof configured === 'string' && configured.trim()) || 'cavoite';
}

async function deactivate() {
    await server?.close();
    server = undefined;
}

class LanguageServer {
    #output;
    #watcher;
    #client;
    #restart;
    #closed = false;

    constructor(output, watcher) {
        this.#output = output;
        this.#watcher = watcher;
    }

    restart() {
        if (this.#closed) {
            return Promise.resolve();
        }
        this.#restart ??= this.#connect()
            .catch(error => this.#output.appendLine(`Cavo language server setup failed: ${error.message}`))
            .finally(() => { this.#restart = undefined; });
        return this.#restart;
    }

    async #connect() {
        await this.#disconnect();
        if (this.#closed) {
            return;
        }
        const command = compilerCommand();
        const client = new LanguageClient('cavo', 'Cavo Language Server', {
            command,
            args: ['lsp', '--stdio'],
            options: { shell: false },
        }, {
            documentSelector: [
                { language: 'cavo', scheme: 'file' },
                { language: 'cavo', scheme: 'untitled' },
            ],
            outputChannel: this.#output,
            synchronize: { fileEvents: this.#watcher },
        });
        this.#client = client;

        // A restart or editor shutdown must remain available during initialization.
        void client.start().catch(error => {
            if (this.#client === client) {
                this.#output.appendLine(`Could not start ${command}: ${error.message}`);
                this.#output.appendLine('Set cavo.server.path to the installed cavoite executable.');
            }
        });
    }

    async #disconnect() {
        const client = this.#client;
        this.#client = undefined;
        try {
            await client?.dispose();
        } catch (error) {
            this.#output.appendLine(`Cavo language server shutdown: ${error.message}`);
        }
    }

    async standardSource(uri, token) {
        const content = await this.#client?.sendRequest('cavo/standardSource', { uri: uri.toString() }, token);
        if (typeof content !== 'string') {
            throw new Error('The configured cavoite could not provide the bundled source.');
        }
        return content;
    }

    async close() {
        this.#closed = true;
        try {
            await this.#restart;
            await this.#disconnect();
        } finally {
            this.#watcher.dispose();
            this.#output.dispose();
        }
    }
}

module.exports = { activate, deactivate };
