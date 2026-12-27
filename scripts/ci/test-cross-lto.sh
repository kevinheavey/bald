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

runner=()
if [[ $platform == unknown-linux-gnu ]]; then
    runner=("$CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_RUNNER")
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for mode in full thin; do
    echo 'int sum(int a, int b) { return a + b; }' |
        "$clang" --target=wasm32 -x c -flto="$mode" -c -o "$work/$mode.o" -
    "${runner[@]}" "target/$target/debug/bald-wasm" --verbose --no-entry --export=sum --threads=1 \
        --lto-library="$BALD_TEST_LTO_LIBRARY" "$work/$mode.o" -o "$work/$mode.wasm"
    node -e '
        const bytes = require("node:fs").readFileSync(process.argv[1]);
        const instance = new WebAssembly.Instance(new WebAssembly.Module(bytes));
        require("node:assert/strict").equal(instance.exports.sum(19, 23), 42);
        console.log(process.argv[1], "passed");
    ' "$work/$mode.wasm"
done
