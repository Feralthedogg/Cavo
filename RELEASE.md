# Install the Cavo 0.1 release candidate

The `v0.1.0-rc.3` archives include `cavoite`, the LLAM SDK built from candidate
commit `cdc98dde`, and prebuilt standard library interfaces and objects.
Choose the archive for your system.

| Packaging environment | Archive |
| --- | --- |
| macOS 26 arm64 | `cavo-0.1.0-rc.3-macos-arm64.tar.gz` |
| macOS 26 Intel | `cavo-0.1.0-rc.3-macos-x86_64.tar.gz` |
| Ubuntu 24.04 x86_64 | `cavo-0.1.0-rc.3-linux-x86_64.tar.gz` |
| Ubuntu 24.04 arm64 | `cavo-0.1.0-rc.3-linux-arm64.tar.gz` |
| Windows Server 2022 x86_64 | `cavo-0.1.0-rc.3-windows-x86_64.zip` |

Install LLVM 23.1.2, Python 3, and a system linker. On macOS, install the Xcode Command
Line Tools and use the LLVM installation matching the SDK manifest. On
Ubuntu, the native tools use the system C development files and liburing.
The Intel macOS SDK needs the shared `libLLVM.23.1.dylib` from LLVM 23.1.2.
The Intel packaging workflow builds the pinned LLVM source with that shared
library enabled.

Download your archive and `SHA256SUMS` into the same directory. Substitute
your archive name and LLVM installation path in these commands.

```sh
archive=cavo-0.1.0-rc.3-macos-arm64.tar.gz
awk -v name="$archive" '$2 == name' SHA256SUMS | shasum -a 256 -c -
tar -xzf "$archive"
export CAVO_LLVM_BIN=/absolute/path/to/llvm-23.1.2/bin
export PATH="$PWD/${archive%.tar.gz}/bin:$PATH"
cavoite doctor
printf 'i32 main() { return 0; }\n' > hello.cavo
cavoite run -O2 hello.cavo
```

On Linux, `sha256sum -c -` can replace `shasum -a 256 -c -`. The launcher
selects the bundled SDK. If your LLVM installation or system SDK changes,
run `cavoite sdk --prebuild-std -o /absolute/path/to/extracted/sdk` to
regenerate the standard library cache for that toolchain.

## Building the current source

The current source pins the official LLAM 3.1.1 release at `ecfed74d` (ABI 2.8).
On Linux and macOS, import the matching archive with `cavoite sdk --llam-archive FILE`.
On Windows UCRT64, build the SDK from the same tagged source with LLVM 23.1.6.
[LLAM 3.1.1 downloads](https://github.com/Feralthedogg/LLAM/releases/tag/v3.1.1)

## Windows

Use the UCRT64 shell with LLVM 23.1.6, linker, GCC, and Python from MSYS2.
Compare the ZIP's `Get-FileHash -Algorithm SHA256` with its entry in
`SHA256SUMS`, then extract the ZIP with `Expand-Archive`. Set
`CAVO_LLVM_BIN` to the absolute UCRT64 bin directory and add the extracted
`bin` directory to `PATH`. Run `cavoite.exe doctor` before a native build.
The executable locates the SDK next to its `bin` directory.

In desktop VS Code, verify the VSIX against its entry in `SHA256SUMS`, then
run **Extensions: Install from VSIX…**. If VS Code does not inherit your
shell's `PATH`, set `cavo.server.path` in user settings to the absolute path
to the extracted `bin/cavoite`. Open a trusted Cavo project to start the
language server. [Editor features](editors/vscode/README.md)

The compiler is distributed under the [MIT license](LICENSE). The SDK's
license and redistribution notices are included in the archive's `sdk/`
directory.
