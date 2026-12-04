# Cavo for Visual Studio Code

Open a `.cavo` file for compiler diagnostics, semantic highlighting, hover, definitions, references, implementations, and ownership and effect inlay hints. Completion uses the receiver type after `.` and can insert namespace imports. Use **F2** to rename a supported symbol across the loaded package graph and the **Go to Symbol** commands to search in the file or workspace. Signature help shows the active argument as you type. Definitions in the bundled standard library open read-only.

**Format Document** uses the same formatter as `cavoite fmt` on the editor buffer. Run a package's tests from the Testing view or with **Cavo: Run Project Tests**. The test runner runs `cavoite test` on files saved to disk and uses the installed native toolchain.

An isolated body edit updates its types and retains navigation in unaffected functions, including while the edited body has errors. After a short idle period, the server reuses verified MIR and reruns borrow, effect, contract, and task checks when a function's body or dependencies change. The first check and changes that invalidate shared declarations or type identities use a complete analysis. The editor publishes results for the current revision.

## Install

1. Install a current `cavoite` build that provides `cavoite lsp --stdio`.
2. In desktop VS Code 1.91 or later, select **Extensions: Install from VSIX…** and choose the Cavo VSIX.
3. Open a Cavo file in a trusted workspace. The extension starts `cavoite` from `PATH`. If needed, set the executable path in your user settings.

```json
{
    "cavo.server.path": "/absolute/path/to/cavoite"
}
```

The extension reconnects when the path changes. Run **Cavo: Restart Language Server** to reconnect manually. Launch errors appear in the **Cavo Language Server** output channel. The language server uses the compiler front end and needs only `cavoite` for editing.

## Package from source

Run these commands in `editors/vscode` with Node.js 22 or later.

```sh
npm ci
npm run package
```

The resulting `cavo-0.2.2.vsix` can be installed from the Extensions view or with `code --install-extension cavo-0.2.2.vsix`.
