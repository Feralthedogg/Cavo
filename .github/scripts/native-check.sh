#!/usr/bin/env bash
# CI and local qualification share the pinned producer and mandatory native tests.
# There is no runtime-policy fallback when admission or image verification fails.
set -euo pipefail

root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd -P)
cd -- "$root"
export CARGO_INCREMENTAL=0 CAVO_NATIVE_REQUIRED=1 CAVO_MANAGED_REQUIRED=1
export PYTHONDONTWRITEBYTECODE=1

fetch_bottle() {
    local name=$1 digest=$2 destination=$3 token
    token=$(curl --fail --silent --show-error \
        "https://ghcr.io/token?service=ghcr.io&scope=repository:homebrew/core/$name:pull" | \
        python3 -c 'import json,sys; print(json.load(sys.stdin)["token"])')
    curl --fail --location --retry 3 \
        --header "Authorization: Bearer $token" \
        "https://ghcr.io/v2/homebrew/core/$name/blobs/sha256:$digest" \
        --output "$destination"
    printf '%s  %s\n' "$digest" "$destination" | shasum -a 256 --check
}

prepare_macos_llvm() (
    if [[ ${GITHUB_ACTIONS:-} != true ]]; then
        printf '%s\n' 'For local macOS builds, set CAVO_LLVM_BIN to a qualified LLVM 23.1.2 installation.' >&2
        return 1
    fi
    local bottles cellar prefix
    mkdir -p -- "$root/target/cavo-ci"
    bottles=$(mktemp -d "$root/target/cavo-ci/bottles.XXXXXX")
    trap 'rm -f -- "$bottles/llvm--23.1.2.arm64_tahoe.bottle.tar.gz" "$bottles/z3--5.1.0.arm64_tahoe.bottle.tar.gz"; rmdir -- "$bottles"' EXIT
    # The official Darwin archive lacks a shared LLVM target. Pin the qualified
    # Homebrew producer and its Z3 SONAME rather than tracking current formulae.
    # homebrew-core: llvm@3a7173a0f17234264c8711d59918002522d13623,
    #               z3@af6aac9be7aa9bb9158db6607c13be5711f21090.
    fetch_bottle z3 5968f6ca3a4c4f2b12e4711b9ca7556fa65a82937f1af7a2a210456ab754adb7 \
        "$bottles/z3--5.1.0.arm64_tahoe.bottle.tar.gz"
    fetch_bottle llvm bc2ff4fa3f9359d3b8b49d70cb1782f9b63040d050ca1316c047d65ed799ec6e \
        "$bottles/llvm--23.1.2.arm64_tahoe.bottle.tar.gz"
    export HOMEBREW_NO_AUTO_UPDATE=1 HOMEBREW_NO_INSTALL_CLEANUP=1
    export HOMEBREW_NO_INSTALLED_DEPENDENTS_CHECK=1
    # Homebrew 7 reads local bottle metadata only with this process-local opt-in.
    # The CI guard and checksum verification above precede all package operations.
    export HOMEBREW_DEVELOPER=1 HOMEBREW_NO_ANALYTICS=1
    prefix=$(brew --prefix)
    cellar=$(brew --cellar)
    if [[ ! -f $prefix/opt/zstd/lib/libzstd.1.dylib ]]; then
        brew install --formula zstd
    fi
    # Dependencies are provided explicitly: installing the current Z3 formula
    # would replace the ABI 5.1 required by this pinned LLVM bottle.
    for package in z3 llvm; do
        if brew list --versions "$package" >/dev/null 2>&1; then
            brew unlink "$package"
        fi
    done
    brew install --formula --force --overwrite --ignore-dependencies \
        "$bottles/z3--5.1.0.arm64_tahoe.bottle.tar.gz" \
        "$bottles/llvm--23.1.2.arm64_tahoe.bottle.tar.gz"
    [[ -f $prefix/opt/z3/lib/libz3.5.1.dylib ]]
    [[ -f $cellar/llvm/23.1.2/lib/libLLVM.23.1.dylib ]]
    [[ $("$cellar/llvm/23.1.2/bin/llvm-config" --version) == 23.1.2 ]]
)

prepare_llvm() {
    local asset digest archive prefix
    if [[ -n ${CAVO_LLVM_BIN:-} ]]; then
        [[ $("$CAVO_LLVM_BIN/llvm-config" --version) == 23.1.2 ]]
        return
    fi
    case "$(uname -s)-$(uname -m)" in
        Linux-x86_64)
            asset=LLVM-23.1.2-Linux-X64.tar.zst
            digest=6382de1c1a210ce5a5cc49d18bc8444d137742e7cbf9b19f4ae602bb1ab52534 ;;
        Linux-aarch64|Linux-arm64)
            asset=LLVM-23.1.2-Linux-ARM64.tar.zst
            digest=143308c82f8e21707be7fdc135d5e0ddd9a46a377ca9f38befc716fd842cb59b ;;
        Darwin-arm64)
            prepare_macos_llvm
            CAVO_LLVM_BIN="$(brew --cellar)/llvm/23.1.2/bin"
            export CAVO_LLVM_BIN
            return ;;
        *) printf '%s\n' 'This qualification script supports Linux x86_64 and ARM64, and macOS ARM64.' >&2; return 1 ;;
    esac
    prefix="$root/target/cavo-ci/llvm-23.1.2"
    if [[ ! -d $prefix ]]; then
        mkdir -p -- "$root/target/cavo-ci"
        archive=$(mktemp "$root/target/cavo-ci/llvm-download.XXXXXX")
        trap 'rm -f -- "$archive"' EXIT
        curl --fail --location --retry 3 \
            "https://github.com/llvm/llvm-project/releases/download/llvmorg-23.1.2/$asset" \
            --output "$archive"
        printf '%s  %s\n' "$digest" "$archive" | shasum -a 256 --check
        mkdir -- "$prefix"
        if [[ $asset == *.zst ]]; then
            zstd --decompress --long=30 --stdout "$archive" | \
                tar --extract --file - --strip-components=1 --directory "$prefix"
        else
            tar -xJf "$archive" --strip-components=1 -C "$prefix"
        fi
        rm -f -- "$archive"
        trap - EXIT
    fi
    export CAVO_LLVM_BIN="$prefix/bin"
    [[ $("$CAVO_LLVM_BIN/llvm-config" --version) == 23.1.2 ]]
}

prepare_sdk() {
    local source="$root/target/cavo-ci/llam" build="$root/target/cavo-ci/llam-build"
    [[ $(git -C "$source" rev-parse HEAD) == 6cda9f84200a2787accdc5c33cdcbfa792793aae ]]
    cmake -S "$source" -B "$build" -G Ninja \
        -DCMAKE_BUILD_TYPE=Release \
        -DCMAKE_C_COMPILER="$CAVO_LLVM_BIN/clang" \
        -DCMAKE_CXX_COMPILER="$CAVO_LLVM_BIN/clang++" \
        -DCMAKE_ASM_COMPILER="$CAVO_LLVM_BIN/clang" \
        -DLLVM_DIR="$CAVO_LLVM_BIN/../lib/cmake/llvm" \
        -DLLAM_MANAGED_TOOLING=required -DLLAM_PREEMPT_TOOLING=off \
        -DLLAM_EXPERIMENTAL_ASYNC_PREEMPT=ON
    cmake --build "$build" --target llam_runtime llam_runtime_shared llam_managed_pass llam_managed_verify --parallel 4
    cargo build --workspace --locked --offline
    export CAVO_LLAM_SDK="$root/target/cavo-native-sdk/llam-3.0.1-6cda9f84"
    export CAVO_SHARED_LIBRARY_SDK="$CAVO_LLAM_SDK"
    target/debug/cavoite sdk --llam-source "$source" --llam-build "$build" -o "$CAVO_LLAM_SDK"
    if [[ -n ${GITHUB_ENV:-} ]]; then
        printf 'CAVO_LLVM_BIN=%s\nCAVO_LLAM_SDK=%s\nCAVO_SHARED_LIBRARY_SDK=%s\n' \
            "$CAVO_LLVM_BIN" "$CAVO_LLAM_SDK" "$CAVO_SHARED_LIBRARY_SDK" >> "$GITHUB_ENV"
    fi
}

smoke() {
    : "${CAVO_LLVM_BIN:?Set CAVO_LLVM_BIN to the LLVM 23.1.2 bin directory}"
    : "${CAVO_LLAM_SDK:?Set CAVO_LLAM_SDK to the prepared LLAM 3.0.1 SDK}"
    target/debug/cavoite doctor
    local status=0
    target/debug/cavoite run examples/native/basic.cavo || status=$?
    if [[ $status != 42 ]]; then
        printf 'Expected example exit status 42, got %s\n' "$status" >&2
        return 1
    fi
}

check_sanitizers() {
    local source="$root/target/cavo-ci/llam" build="$root/target/cavo-ci/llam-build"
    local prefix="$root/target/cavo-ci" name sanitized
    for name in address thread; do
        sanitized="$prefix/llam-$name"
        cmake -S "$source" -B "$sanitized" -G Ninja -DCMAKE_BUILD_TYPE=Release \
            -DCMAKE_C_COMPILER="$CAVO_LLVM_BIN/clang" \
            -DCMAKE_C_FLAGS="-fsanitize=$name -fno-omit-frame-pointer" \
            -DLLAM_MANAGED_TOOLING=off -DLLAM_PREEMPT_TOOLING=off \
            -DLLAM_EXPERIMENTAL_ASYNC_PREEMPT=ON
        cmake --build "$sanitized" --target llam_runtime --parallel 4
    done
    export CAVO_FIBER_SANITIZER_SDK="$prefix/llam-fiber-sanitizers-sdk"
    target/debug/cavoite sdk --llam-source "$source" --llam-build "$build" \
        --llam-asan-build "$prefix/llam-address" --llam-tsan-build "$prefix/llam-thread" \
        -o "$CAVO_FIBER_SANITIZER_SDK"
    cargo test --workspace --locked --offline --test native_cli \
        managed_native_sanitizers_execute_admitted_tasks
}

build_lld() (
    local work="$root/target/cavo-ci/lld" archive
    mkdir -p -- "$work/source"
    archive=$(mktemp "$work/llvm-source.XXXXXX")
    trap 'rm -f -- "$archive"' EXIT
    curl --fail --location --retry 3 \
        https://github.com/llvm/llvm-project/releases/download/llvmorg-23.1.2/llvm-project-23.1.2.src.tar.xz \
        --output "$archive"
    printf '%s  %s\n' c98bbef08a2b4c2613cd50e9aa9ae7b69b1fe6c16b2c40373bc0ab6116fdf78a "$archive" | shasum -a 256 --check
    tar -xJf "$archive" -C "$work/source" --strip-components=1 \
        llvm-project-23.1.2.src/lld llvm-project-23.1.2.src/cmake llvm-project-23.1.2.src/third-party
    cmake -S "$work/source/lld" -B "$work/build" -G Ninja -DCMAKE_BUILD_TYPE=Release \
        -DCMAKE_C_COMPILER="$CAVO_LLVM_BIN/clang" -DCMAKE_CXX_COMPILER="$CAVO_LLVM_BIN/clang++" \
        -DLLVM_DIR="$CAVO_LLVM_BIN/../lib/cmake/llvm" -DLLVM_INCLUDE_TESTS=OFF
    cmake --build "$work/build" --target lld --parallel 4
    if [[ ! -x $work/build/bin/ld.lld ]]; then
        ln -s lld "$work/build/bin/ld.lld"
    fi
    "$work/build/bin/ld.lld" --version
)

check_link_optimization() {
    if ! "$CAVO_LLVM_BIN/ld.lld" --version 2>/dev/null | grep -Eq '\b23\.1\.2\b' &&
       ! ld.lld --version 2>/dev/null | grep -Eq '\b23\.1\.2\b'; then
        build_lld
        export PATH="$root/target/cavo-ci/lld/build/bin:$PATH"
    fi
    CAVO_LINK_OPTIMIZATION_REQUIRED=1 \
        cargo test --workspace --locked --offline --test native_cli managed_link_optimizations_keep_qualified_images
}

check_windows() {
    local source="$root/target/cavo-ci/llam" build="$root/target/cavo-ci/llam-build"
    [[ $(git -C "$source" rev-parse HEAD) == 6cda9f84200a2787accdc5c33cdcbfa792793aae ]]
    export CAVO_LLVM_BIN
    CAVO_LLVM_BIN=$(cygpath -am /ucrt64/bin)
    [[ $("$CAVO_LLVM_BIN/llvm-config.exe" --version) == 23.1.6 ]]
    cmake -S "$source" -B "$build" -G Ninja -DCMAKE_BUILD_TYPE=Release \
        -DCMAKE_C_COMPILER=gcc -DCMAKE_CXX_COMPILER=clang++ \
        -DLLVM_DIR="$(cygpath -am /ucrt64/lib/cmake/llvm)" \
        -DLLAM_MANAGED_TOOLING=required -DLLAM_PREEMPT_TOOLING=off \
        -DLLAM_EXPERIMENTAL_ASYNC_PREEMPT=ON
    cmake --build "$build" --target llam_runtime llam_runtime_shared llam_managed_pass llam_managed_verify --parallel 4
    cargo build --workspace --locked --offline
    export CAVO_LLAM_SDK
    CAVO_LLAM_SDK=$(cygpath -am "$root/target/cavo-native-sdk/llam-3.0.1-6cda9f84")
    target/debug/cavoite.exe sdk --llam-source "$source" --llam-build "$build" -o "$CAVO_LLAM_SDK"
    cargo test --workspace --locked --offline --test native_cli managed_build_run_and_doctor_report_real_admission
    CAVO_SHARED_LIBRARY_SDK="$CAVO_LLAM_SDK" \
        cargo test --workspace --locked --offline --test native_cli separately_sealed_cavo_images_use_a_typed_managed_call
}

case "${1:-}" in
    prepare) prepare_llvm; prepare_sdk ;;
    check)
        cargo test --workspace --locked --offline
        cargo test --workspace --release --locked --offline
        smoke ;;
    check-sanitizers) check_sanitizers ;;
    check-link-optimization) check_link_optimization ;;
    check-windows) check_windows ;;
    smoke) smoke ;;
    *) printf 'Usage: %s prepare|check|check-sanitizers|check-link-optimization|check-windows|smoke\n' "$0" >&2; exit 2 ;;
esac
