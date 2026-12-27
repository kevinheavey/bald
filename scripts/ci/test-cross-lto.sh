#!/usr/bin/env bash
# Build with an x86-64 Rust host and run the ARM64 product on the runner.
set -euo pipefail
case "$1" in
    linux-gnu) platform=unknown-linux-gnu ;;
    apple-darwin|pc-windows-msvc) platform=$1 ;;
    *) echo "unknown platform: $1" >&2; exit 1 ;;
esac
clang=$2
target=aarch64-$platform
host=x86_64-$platform
version=$(awk -F'"' '/^channel = / {print $2}' rust-toolchain.toml)
rustup toolchain install "$version-$host" --profile minimal --target "$target" --force-non-host --no-self-update
export RUSTUP_TOOLCHAIN="$version-$host"
rustc -vV
rustc -vV | grep -Fx "host: $host"
cargo test --locked --target "$target" -p bald-lto-built --features lto
cargo build --locked --target "$target" -p bald-wasm --bin bald-wasm

# Build the CLI for the host. The SDK and compiler come from the same
# target-qualified environment variables used by the Cargo build above.
cargo build --locked -p bald-lto-build
work=$(mktemp -d)
complete=false
trap 'rm -rf "$work"; if [[ $complete != true ]]; then exit 1; fi' EXIT
exe=bald-wasm
if [[ $platform == pc-windows-msvc ]]; then exe=bald-wasm.exe; fi
mkdir -p "$work/release/bin"
cp "target/$target/debug/$exe" "$work/release/bin/$exe"

# Keep the array nonempty for Bash 3.2 on macOS.
run_link() {
    local mode=$1 route=$2 binary=$3
    shift 3
    local linker=("$binary")
    if [[ $platform == unknown-linux-gnu ]]; then
        linker=("$CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_RUNNER" "${linker[@]}")
    fi
    local output="$work/$mode-$route.wasm"
    "${linker[@]}" --verbose --no-entry --export=sum --threads=1 "$@" \
        --lto-library="$BALD_TEST_LTO_LIBRARY" "$work/$mode.o" -o "$output" 2>&1 | tee "$output.log"
    # An embedded fallback could make a broken release catalog look usable.
    if [[ $route == catalog ]]; then grep -E 'using LTO helper .*lto-helpers' "$output.log"; fi
    node -e '
        const bytes = require("node:fs").readFileSync(process.argv[1]);
        const instance = new WebAssembly.Instance(new WebAssembly.Module(bytes));
        require("node:assert/strict").equal(instance.exports.sum(19, 23), 42);
        console.log(process.argv[1], "passed");
    ' "$output"
}
for mode in full thin; do
    echo 'int sum(int a, int b) { return a + b; }' |
        "$clang" --target=wasm32 -x c -flto="$mode" -c -o "$work/$mode.o" -
    run_link "$mode" embedded "target/$target/debug/$exe"
done

target/debug/bald-lto-build --target "$target" --install-dir "$work/standalone"
helpers=("$work"/standalone/*bald-lto-*)
[[ ${#helpers[@]} == 1 && -f ${helpers[0]} ]]
target/debug/bald-lto-build --target "$target" --bundle-dir "$work/release/lib/bald/lto-helpers"
for mode in full thin; do
    run_link "$mode" standalone "target/$target/debug/$exe" --lto-adapter="${helpers[0]}"
    run_link "$mode" catalog "$work/release/bin/$exe"
done
complete=true
