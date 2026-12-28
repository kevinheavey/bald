#!/usr/bin/env bash
# Build with an x86-64 Rust host and execute the target linker.
set -euo pipefail
target=$1
clang=$2
runner=
case "$target" in
    *-unknown-linux-gnu|*-unknown-linux-musl)
        host=x86_64-unknown-linux-gnu
        # Match Cargo's runner for emulated targets. Dynamic musl runs directly.
        key=CARGO_TARGET_$(echo "$target" | tr 'a-z-' 'A-Z_')_RUNNER
        runner=${!key:-}
        ;;
    aarch64-apple-darwin) host=x86_64-apple-darwin ;;
    aarch64-pc-windows-msvc) host=x86_64-pc-windows-msvc ;;
    *) echo "unknown target: $target" >&2; exit 1 ;;
esac
[[ $target != "$host" ]]
version=$(awk -F'"' '/^channel = / {print $2}' rust-toolchain.toml)
rustup toolchain install "$version-$host" --profile minimal --target "$target" --force-non-host --no-self-update
export RUSTUP_TOOLCHAIN="$version-$host"
rustc -vV
rustc -vV | grep -Fx "host: $host"
cargo test --locked --target "$target" -p bald-lto-built --features lto
cargo build --locked --target "$target" -p bald-wasm --bin bald-wasm
if [[ $target == *-linux-musl ]]; then
    readelf -l "target/$target/debug/bald-wasm" | grep 'Requesting program interpreter: .*ld-musl-'
fi

# Build the CLI for the host. The SDK and compiler come from the same
# target-qualified environment variables used by the Cargo build above.
cargo build --locked -p bald-lto-build
work=$(mktemp -d)
complete=false
trap 'rm -rf "$work"; if [[ $complete != true ]]; then exit 1; fi' EXIT
exe=bald-wasm
if [[ $target == *-windows-msvc ]]; then exe=bald-wasm.exe; fi
mkdir -p "$work/release/bin"
cp "target/$target/debug/$exe" "$work/release/bin/$exe"

# Keep the array nonempty for Bash 3.2 on macOS.
run_link() {
    local mode=$1 route=$2 binary=$3
    shift 3
    local linker=("$binary")
    if [[ -n $runner ]]; then
        linker=("$runner" "${linker[@]}")
    fi
    local output="$work/$mode-$route.wasm"
    "${linker[@]}" --verbose --no-entry --export=sum --threads=1 "$@" \
        --lto-library="$BALD_TEST_LTO_LIBRARY" "$work/$mode.o" -o "$output" 2>&1 | tee "$output.log"
    # A fallback can produce valid Wasm even if the selected helper is broken.
    case "$route" in
        embedded) grep -q 'using LTO helper .*bald[/\\]lto[/\\]' "$output.log" ;;
        standalone) grep -q 'using LTO helper .*standalone' "$output.log" ;;
        catalog) grep -q 'using LTO helper .*lto-helpers' "$output.log" ;;
    esac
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
