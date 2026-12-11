#!/usr/bin/env bash
# CI and local qualification share the pinned producer and mandatory native tests.
# There is no runtime-policy fallback when admission or image verification fails.
set -euo pipefail

root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd -P)
cd -- "$root"
export CARGO_INCREMENTAL=0 CAVO_NATIVE_REQUIRED=1 CAVO_MANAGED_REQUIRED=1
export PYTHONDONTWRITEBYTECODE=1
llam_version=3.1.1
llam_revision=ecfed74d0d00b8448f8b0fd57a1941915f205b57
llam_sdk=llam-3.1.1-ecfed74d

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

prepare_intel_macos_llvm() (
    local work="$root/target/cavo-ci/llvm-23.1.2-intel"
    local archive="$work/llvm-project-23.1.2.src.tar.xz"
    if [[ ${GITHUB_ACTIONS:-} != true ]]; then
        printf '%s\n' 'Set CAVO_LLVM_BIN to an Intel LLVM 23.1.2 build with libLLVM.' >&2
        return 1
    fi
    mkdir -p -- "$work/source"
    trap 'rm -f -- "$archive"' EXIT
    curl --fail --location --retry 3 \
        "https://github.com/llvm/llvm-project/releases/download/llvmorg-23.1.2/${archive##*/}" \
        --output "$archive"
    printf '%s  %s\n' c98bbef08a2b4c2613cd50e9aa9ae7b69b1fe6c16b2c40373bc0ab6116fdf78a "$archive" | shasum -a 256 --check
    tar -xJf "$archive" -C "$work/source" --strip-components=1 \
        llvm-project-23.1.2.src/llvm llvm-project-23.1.2.src/clang \
        llvm-project-23.1.2.src/cmake llvm-project-23.1.2.src/third-party llvm-project-23.1.2.src/libc
    # The Intel plugin imports the same shared LLVM ABI as the arm64 SDK.
    cmake -S "$work/source/llvm" -B "$work/build" -G Ninja \
        -DCMAKE_BUILD_TYPE=Release -DLLVM_ENABLE_PROJECTS=clang \
        '-DCMAKE_C_FLAGS_RELEASE=-O1 -DNDEBUG' '-DCMAKE_CXX_FLAGS_RELEASE=-O1 -DNDEBUG' \
        -DLLVM_TARGETS_TO_BUILD=X86 -DLLVM_BUILD_LLVM_DYLIB=ON -DLLVM_LINK_LLVM_DYLIB=ON \
        -DCLANG_ENABLE_STATIC_ANALYZER=OFF -DCLANG_ENABLE_ARCMT=OFF \
        -DLLVM_INCLUDE_TESTS=OFF -DCLANG_INCLUDE_TESTS=OFF -DLLVM_INCLUDE_BENCHMARKS=OFF \
        -DLLVM_ENABLE_ZSTD=OFF -DLLVM_ENABLE_ZLIB=OFF -DLLVM_ENABLE_LIBXML2=OFF
    cmake --build "$work/build" --parallel 4 --target \
        clang clang-resource-headers llc opt llvm-ar llvm-config llvm-link llvm-nm llvm-objcopy llvm-objdump
    [[ $("$work/build/bin/llvm-config" --version) == 23.1.2 ]]
    [[ -f $work/build/lib/libLLVM.23.1.dylib ]]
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
        Linux-aarch64)
            asset=LLVM-23.1.2-Linux-ARM64.tar.zst
            digest=143308c82f8e21707be7fdc135d5e0ddd9a46a377ca9f38befc716fd842cb59b ;;
        Darwin-arm64)
            prepare_macos_llvm
            CAVO_LLVM_BIN="$(brew --cellar)/llvm/23.1.2/bin"
            export CAVO_LLVM_BIN
            return ;;
        Darwin-x86_64)
            prepare_intel_macos_llvm
            CAVO_LLVM_BIN="$root/target/cavo-ci/llvm-23.1.2-intel/build/bin"
            export CAVO_LLVM_BIN
            return ;;
        *) printf '%s\n' 'This qualification script supports Linux and macOS on x86_64 and arm64.' >&2; return 1 ;;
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
    [[ $(git -C "$source" rev-parse HEAD) == "$llam_revision" ]]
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
    local sdk="$root/target/cavo-native-sdk/$llam_sdk"
    target/debug/cavoite sdk --llam-source "$source" --llam-build "$build" -o "$sdk"
    use_sdk "$sdk"
}

use_sdk() {
    export CAVO_LLAM_SDK="$1" CAVO_SHARED_LIBRARY_SDK="$1"
    if [[ -n ${GITHUB_ENV:-} ]]; then
        printf 'CAVO_LLVM_BIN=%s\nCAVO_LLAM_SDK=%s\nCAVO_SHARED_LIBRARY_SDK=%s\n' \
            "$CAVO_LLVM_BIN" "$CAVO_LLAM_SDK" "$CAVO_SHARED_LIBRARY_SDK" >> "$GITHUB_ENV"
    fi
}

prepare_published_sdk() (
    local compiler=$1 sdk=$2 asset download platform target
    platform=$(uname -s)-$(uname -m)
    case "$platform" in
        Linux-x86_64) target=linux-x86_64 ;;
        Linux-aarch64) target=linux-aarch64 ;;
        Darwin-x86_64) target=macos-x86_64 ;;
        Darwin-arm64) target=macos-aarch64 ;;
        *) printf 'No pinned LLAM %s release SDK for %s\n' "$llam_version" "$platform" >&2; return 1 ;;
    esac
    asset="llam-$llam_version-$target.tar.xz"
    mkdir -p -- "$root/target/cavo-ci"
    download=$(mktemp -d "$root/target/cavo-ci/llam-download.XXXXXX")
    trap 'rm -f -- "$download/$asset"; rmdir -- "$download"' EXIT
    curl --fail --location --retry 3 --silent --show-error \
        "https://github.com/Feralthedogg/LLAM/releases/download/v$llam_version/$asset" --output "$download/$asset"
    "$compiler" sdk --llam-archive "$download/$asset" -o "$sdk"
)

prepare_release() {
    prepare_llvm
    cargo build --workspace --release --locked --offline
    local sdk="$root/target/cavo-native-sdk/$llam_sdk"
    prepare_published_sdk target/release/cavoite "$sdk"
    use_sdk "$sdk"
}

check_release_sdk() {
    local sdk="$root/target/cavo-ci/llam-release-sdk"
    prepare_published_sdk target/debug/cavoite "$sdk"
    target/debug/cavoite sdk --prebuild-std -o "$sdk"
    CAVO_LLAM_SDK="$sdk" smoke
    CAVO_LLAM_SDK="$sdk" CAVO_SHARED_LIBRARY_SDK="$sdk" \
        python3 -B "$root/.github/scripts/bounded.py" --seconds 180 -- \
        cargo test --workspace --locked --offline --test c_abi managed_shared_library_exports_qualified_c_functions
    use_sdk "$sdk"
}

smoke() {
    : "${CAVO_LLVM_BIN:?Set CAVO_LLVM_BIN to the LLVM 23.1.2 bin directory}"
    : "${CAVO_LLAM_SDK:?Set CAVO_LLAM_SDK to a prepared LLAM SDK}"
    target/debug/cavoite doctor
    local status=0
    target/debug/cavoite run examples/native/basic.cavo || status=$?
    if [[ $status != 42 ]]; then
        printf 'Expected example exit status 42, got %s\n' "$status" >&2
        return 1
    fi
}

check_arm64() {
    check_pinned_llam
    python3 -B "$root/.github/scripts/bounded.py" --seconds 300 -- \
        cargo test --workspace --release --locked --offline --lib native_capture_and_restore_of_
    python3 -B "$root/.github/scripts/bounded.py" --seconds 900 -- \
        cargo test --workspace --release --locked --offline \
        --test contracts --test optimization_mutations --test reference --test developer_tools \
        --test os_surface --test db_persistence --test db_stage3 --test db_tcp --test c_abi \
        --test json_package --test http_stack --test tls_stack
    python3 -B "$root/.github/scripts/bounded.py" --seconds 120 -- \
        python3 -B "$root/.github/scripts/frontend-corpus.py" --compiler target/release/cavoite
    python3 -B "$root/.github/scripts/bounded.py" --seconds 60 -- bash "$root/.github/scripts/native-check.sh" smoke
}

check_pinned_llam() {
    local build="$root/target/cavo-ci/llam-build" scheduler="" case_name x86_cpus=0
    local -a targets=(test_api_usability test_multi_runtime_core)
    case "$(uname -s)-$(uname -m)" in
        Darwin-arm64)
            scheduler=test_darwin_arm64_async_scheduler_real
            targets+=("$scheduler" test_async_context_darwin) ;;
        Linux-aarch64)
            scheduler=test_linux_arm64_async_scheduler_real
            targets+=("$scheduler" test_async_context_linux_arm64) ;;
        Linux-x86_64)
            targets+=(test_async_preempt_linux_x86_64)
            x86_cpus=$(nproc)
            if (( x86_cpus >= 4 )); then
                targets+=(test_async_preempt_multi_linux_x86_64)
            fi ;;
    esac
    cmake --build "$build" --parallel 4 --target "${targets[@]}"
    run_llam_test "$build/test_api_usability"
    if [[ $(uname -s)-$(uname -m) == Linux-x86_64 ]]; then
        run_llam_test "$build/test_multi_runtime_core" --case host_try_ops_ignore_default_runtime_race
    fi
    run_llam_test "$build/test_multi_runtime_core"
    if [[ -n $scheduler ]]; then
        for case_name in repeat capture-late restore-early-exit ready-drain offload isolation pending-signal observed-cooperative; do
            run_llam_test "$build/$scheduler" "--$case_name"
        done
        if [[ $(uname -s) == Darwin ]]; then
            run_llam_test "$build/test_async_context_darwin"
            for case_name in neon general resume; do
                run_llam_test "$build/test_async_context_darwin" "--fail-$case_name"
            done
        else
            run_llam_test "$build/test_async_context_linux_arm64"
        fi
    elif [[ $(uname -s)-$(uname -m) == Linux-x86_64 ]]; then
        run_llam_test "$build/test_async_preempt_linux_x86_64"
        if (( x86_cpus >= 4 )); then
            check_x86_multi "$build/test_async_preempt_multi_linux_x86_64" "$x86_cpus"
        else
            printf '%s\n' 'NOT_RUN: test_async_preempt_multi_linux_x86_64 needs at least four CPUs.'
        fi
    fi
}

run_llam_test() {
    python3 -B "$root/.github/scripts/bounded.py" --seconds 60 -- "$@"
}

check_x86_multi() {
    local output status=0
    if (( $2 >= 6 )); then
        run_llam_test "$1"
        return
    fi
    output=$(run_llam_test "$1" 2>&1) || status=$?
    printf '%s\n' "$output"
    # The pinned suite prints this after its last four-CPU case. Accept a
    # resource skip only when it reaches the six-CPU offlining case.
    if [[ $status == 77 && $output == *'malformed/zero/overflow resource config rejected before activation'* ]]; then
        printf '%s\n' 'NOT_RUN: dynamic idle-domain offlining needs six CPUs.'
        return
    fi
    return "$status"
}

check_compiler_debug() {
    python3 -B "$root/.github/scripts/bounded.py" --seconds 4500 -- cargo test --workspace --locked --offline --no-fail-fast
}

check_compiler_release() {
    python3 -B "$root/.github/scripts/bounded.py" --seconds 2400 -- cargo test --workspace --release --locked --offline --no-fail-fast
    python3 -B "$root/.github/scripts/bounded.py" --seconds 120 -- \
        python3 -B "$root/.github/scripts/frontend-corpus.py" --compiler target/release/cavoite
    python3 -B "$root/.github/scripts/bounded.py" --seconds 60 -- bash "$root/.github/scripts/native-check.sh" smoke
}

check_compiler() {
    check_compiler_debug
    check_compiler_release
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
    python3 -B "$root/.github/scripts/bounded.py" --seconds 180 -- \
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

prepare_windows_llvm() (
    if [[ -x /ucrt64/bin/llvm-config.exe && $(/ucrt64/bin/llvm-config.exe --version) == 23.1.6 ]]; then
        return
    fi
    if [[ ${GITHUB_ACTIONS:-} != true ]]; then
        printf '%s\n' 'Install matching UCRT64 LLVM and Clang 23.1.6 packages.' >&2
        return 1
    fi
    local staging package package_file
    local -a archives=()
    mkdir -p -- "$root/target/cavo-ci"
    staging=$(mktemp -d "$root/target/cavo-ci/ucrt-llvm.XXXXXX")
    trap 'for package_file in "${archives[@]}"; do rm -f -- "$package_file" "$package_file.sig"; done; rm -f -- "$staging/pacman.conf"; rmdir -- "$staging"' EXIT
    # All six packages come from the same split package build.
    for package in clang clang-libs lld llvm llvm-libs llvm-tools; do
        package_file="mingw-w64-ucrt-x86_64-$package-23.1.6-1-any.pkg.tar.zst"
        archives+=("$staging/$package_file")
        curl --fail --location --retry 3 "https://repo.msys2.org/mingw/ucrt64/$package_file" \
            --output "$staging/$package_file"
        curl --fail --location --retry 3 "https://repo.msys2.org/mingw/ucrt64/$package_file.sig" \
            --output "$staging/$package_file.sig"
    done
    # Use pacman's existing trusted keyring without modifying the runner's
    # configuration. Local archives require a signature in this transaction.
    awk '/^LocalFileSigLevel[[:space:]]*=/ { next }
         { print }
         /^\[options\]$/ { print "LocalFileSigLevel = Required" }' \
        /etc/pacman.conf > "$staging/pacman.conf"
    pacman --config "$staging/pacman.conf" -U --noconfirm "${archives[@]}"
)

prepare_windows() {
    local profile=${1:-debug}
    local -a cargo_args=(--workspace --locked --offline)
    if [[ $profile == release ]]; then
        cargo_args+=(--release)
    fi
    local source="$root/target/cavo-ci/llam" build="$root/target/cavo-ci/llam-build"
    [[ $(git -C "$source" rev-parse HEAD) == "$llam_revision" ]]
    local sdk
    prepare_windows_llvm
    CAVO_LLVM_BIN=$(cygpath -am /ucrt64/bin)
    export CAVO_LLVM_BIN
    [[ $("$CAVO_LLVM_BIN/llvm-config.exe" --version) == 23.1.6 ]]
    cmake -S "$source" -B "$build" -G Ninja -DCMAKE_BUILD_TYPE=Release \
        -DCMAKE_C_COMPILER=gcc -DCMAKE_CXX_COMPILER=clang++ \
        -DLLVM_DIR="$(cygpath -am /ucrt64/lib/cmake/llvm)" \
        -DLLAM_MANAGED_TOOLING=required -DLLAM_PREEMPT_TOOLING=off \
        -DLLAM_EXPERIMENTAL_ASYNC_PREEMPT=ON -DLLAM_WINDOWS_ASYNC_SCHEDULER_ORACLE=ON
    cmake --build "$build" --target llam_runtime llam_runtime_shared llam_managed_pass llam_managed_verify --parallel 4
    cargo build "${cargo_args[@]}"
    sdk=$(cygpath -am "$root/target/cavo-native-sdk/$llam_sdk")
    "target/$profile/cavoite.exe" sdk --llam-source "$source" --llam-build "$build" -o "$sdk"
    use_sdk "$sdk"
}

check_windows_shared() {
    : "${CAVO_SHARED_LIBRARY_SDK:?Prepare the Windows LLAM SDK first}"
    cargo test --workspace --locked --offline --test c_abi managed_shared_library_exports_qualified_c_functions
}

check_windows_io() {
    : "${CAVO_LLAM_SDK:?Prepare the Windows LLAM SDK first}"
    cargo test --workspace --locked --offline --test native_cli managed_build_run_and_doctor_report_real_admission
    cargo test --workspace --locked --offline --test native_cli managed_run_exports_a_bounded_task_trace
    cargo test --workspace --locked --offline --test native_cli managed_native_schedule_replays_the_checked_transitions
    cargo test --workspace --locked --offline --test native_incremental unused_search_directories_preserve_the_native_executable
    CAVO_WINDOWS_TEST_CC="$CAVO_LLVM_BIN/gcc.exe" CAVO_WINDOWS_REQUIRE_REPARSE=1 \
        cargo test --workspace --locked --offline --test std_foundation windows_system_services
    check_windows_adapters
}

check_windows_legacy_preemption() {
    local build="$root/target/cavo-ci/llam-build"
    cmake --build "$build" --parallel 4 --target \
        test_windows_async_scheduler_oracle test_windows_async_public_oracle
    ctest --test-dir "$build" --output-on-failure --no-tests=error --verbose \
        -R '^test_windows_async_(scheduler_oracle|public_(valid|negatives))$'
}

check_windows_preemption() {
    cargo test --workspace --locked --offline --lib native_capture_and_restore_of_ -- --test-threads=1
    cargo test --workspace --locked --offline --lib real_native_thread_is_shared_by_parent_and_local_child_across_park
    cargo test --workspace --locked --offline --test thread_executor native_ -- --test-threads=1
}

check_windows_https() (
    : "${CAVO_LLAM_SDK:?Prepare the Windows LLAM SDK first}"
    local scratch archive
    scratch=$(mktemp -d "$root/target/cavo-ci/openssl3.XXXXXX")
    trap 'rm -rf -- "$scratch"' EXIT
    # MSYS2's rolling OpenSSL package is on ABI 4. Use the published ABI 3
    # package in isolation from the toolchain's own TLS libraries.
    archive=mingw-w64-ucrt-x86_64-openssl-3.6.5-1-any.pkg.tar.zst
    curl --fail --location --retry 3 --silent --show-error \
        "https://repo.msys2.org/mingw/ucrt64/$archive" --output "$scratch/$archive"
    (
        cd "$scratch"
        printf '%s  %s\n' 773e021ebad83f14b5c103db467411e8ff064663e1c7e7f730e2be72f4117064 "$archive" \
            | sha256sum --check
        zstd -dc "$archive" | tar -xf - ucrt64/bin/openssl.exe ucrt64/bin/libssl-3-x64.dll \
            ucrt64/bin/libcrypto-3-x64.dll ucrt64/etc/ssl/openssl.cnf
    )
    CAVO_OPENSSL_BIN="$(cygpath -am "$scratch/ucrt64/bin/openssl.exe")" \
        CAVO_OPENSSL_LIBRARY="$(cygpath -am "$scratch/ucrt64/bin/libssl-3-x64.dll")" \
        OPENSSL_CONF="$(cygpath -am "$scratch/ucrt64/etc/ssl/openssl.cnf")" \
        cargo test --workspace --locked --offline --test tls_stack https_loopback_with_managed_io -- --exact --nocapture
)

check_windows_adapters() (
    local scratch
    scratch=$(mktemp -d "$root/target/cavo-ci/windows-adapters.XXXXXX")
    trap 'rm -rf -- "$scratch"' EXIT
    cat "$root"/compiler/runtime/win_sys_io.h "$root"/compiler/runtime/win_sys_net.c \
        "$root"/compiler/runtime/win_sys_fs.c "$root"/compiler/runtime/win_sys_process.c \
        "$root"/compiler/runtime/win_sys_io.c "$root"/compiler/tests/fixtures/windows-sys-io.c >"$scratch/adapters.c"
    "$CAVO_LLVM_BIN/gcc.exe" -std=c11 -O2 -Wall -Wextra -Werror -municode \
        -I "$root/compiler/runtime" "$root/compiler/runtime/sys_io.c" "$scratch/adapters.c" \
        -lws2_32 -lbcrypt -o "$scratch/adapters.exe"
    cd "$scratch"
    ./adapters.exe
    "$root/target/debug/cavoite.exe" run -O2 --runtime=llam "$root/compiler/tests/fixtures/windows-services.cavo"
)
case "${1:-}" in
    prepare) prepare_llvm; prepare_sdk ;;
    prepare-release) prepare_release ;;
    check-release-sdk) check_release_sdk ;;
    check) check_pinned_llam; check_compiler ;;
    check-runtime) check_pinned_llam ;;
    check-compiler) check_compiler ;;
    check-compiler-debug) check_compiler_debug ;;
    check-compiler-release) check_compiler_release ;;
    check-arm64) check_arm64 ;;
    check-sanitizers) check_sanitizers ;;
    check-link-optimization) check_link_optimization ;;
    prepare-windows) prepare_windows ;;
    prepare-windows-release) prepare_windows release ;;
    check-windows) prepare_windows; check_windows_io; check_windows_legacy_preemption; check_windows_preemption; check_windows_https; check_windows_shared ;;
    check-windows-io) check_windows_io ;;
    check-windows-legacy-preemption) check_windows_legacy_preemption ;;
    check-windows-preemption) check_windows_preemption ;;
    check-windows-https) check_windows_https ;;
    check-windows-shared) check_windows_shared ;;
    smoke) smoke ;;
    *) printf 'Usage: %s prepare|prepare-release|check-release-sdk|check|check-runtime|check-compiler|check-compiler-debug|check-compiler-release|check-arm64|check-sanitizers|check-link-optimization|prepare-windows|prepare-windows-release|check-windows|check-windows-io|check-windows-legacy-preemption|check-windows-preemption|check-windows-https|check-windows-shared|smoke\n' "$0" >&2; exit 2 ;;
esac
