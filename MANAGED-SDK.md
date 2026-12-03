# Cavo native builds with LLAM 3.0.1

Cavo pins LLAM 3.0.1 with public ABI 2.7 and LLPM v2. Use LLVM 23.1.2 on Linux
and macOS, or UCRT64 LLVM 23.1.6 on Windows x64. The exact LLAM commit and
source identities are in the compiler's [SDK configuration](compiler/src/native/sdk.rs).

Configure LLAM with `LLAM_MANAGED_TOOLING=required`. Build `llam_runtime`,
`llam_runtime_shared`, `llam_managed_pass` and `llam_managed_verify`. Prepare
the Cavo SDK with `cavoite sdk --llam-source DIR --llam-build DIR -o PREFIX`.
Set `CAVO_LLAM_SDK=PREFIX` and `CAVO_LLVM_BIN` to the matching LLVM bin
directory. Run `cavoite doctor` to check the SDK identities and native admission.

Cavo checks managed objects with the native verifier and seals and verifies the
linked image. The runtime checks image registration and native worker support
before starting an async-required task.

## Calls between managed images

Build the provider with `cavoite build --emit=shared --release -o LIB provider.cavo`.
An `extern "C"` function definition exports a typed managed entry. This compiler
supports fixed-width 32- and 64-bit integers, f32 and f64, raw pointers and void
results at this boundary. The caller declares that function with the same C ABI.

Run `cavoite check --emit=interface client.cavo` to obtain the declaration
fingerprint. Write a [versioned external summary](compiler/tests/external.rs)
with the provider's SHA-256, ABI fingerprint, and reviewed effects. Resolve the
summary's own digest with `cavoite summary-id FILE`.

```sh
cavoite run --link-managed LIB --summary FILE --trust-summary DIGEST client.cavo
```

The compiler checks the provider seal and matches the trusted summary to the
provider bytes. LLAM checks the imported entry's ABI and qualification during
runtime registration. The executable and provider link to the same LLAM shared
runtime. ELF and Mach-O builds record the necessary library search paths.
For an independently launched Windows program, deploy the DLLs with the
executable or include their directories and the SDK's `bin` in `PATH`.

## Sanitizer profiles

On Linux and macOS, build separate LLAM runtime archives with Clang
`-fsanitize=address` or `-fsanitize=thread`. Pass the corresponding build paths
to `cavoite sdk` with `--llam-asan-build` and `--llam-tsan-build`. Run your
program with `cavoite run --sanitize=address` or `--sanitize=thread`. Cavo
instruments LLVM IR before managed qualification and the executable requests
async-required admission. These profiles use the matching static LLAM runtime.
The shared-image and sanitizer profiles are qualified independently.
