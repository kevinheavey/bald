#!/usr/bin/env bash
# Exercise selected packages with the pinned tools: scripts/test-aeneas-control.sh FORK
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
fork=$(cd "${1:?expected Aeneas fork}" && pwd)
"$root/scripts/check-aeneas-build.sh" "$fork"
source "$root/scripts/aeneas-control.sh"
control_environment
charon=$fork/charon/bin/charon
aeneas=$fork/bin/aeneas
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
tree=$out/tree
export CARGO_TARGET_DIR=$out/target CHARON_TOOLCHAIN_IS_IN_PATH=1
mkdir -p "$tree"/{src,dep/src} "$out"/{before,after}
cd "$tree"
cat >Cargo.toml <<'TOML'
[package]
name = "bald-route"
version = "0.1.0"
edition = "2024"

[dependencies]
dep = { path = "dep" }
TOML
cat >dep/Cargo.toml <<'TOML'
[package]
name = "dep"
version = "0.1.0"
edition = "2024"
TOML
echo 'fn main() { println!("cargo:rustc-env=HOST_RAN=yes"); }' >build.rs
cat >src/lib.rs <<'RS'
const _: &str = env!("HOST_RAN");
pub fn route() -> u32 { dep::value!() }
RS
echo '#[macro_export] macro_rules! value { () => { 17 } }' >dep/src/lib.rs
echo 'route route bald_route::route' >"$out/manifest"
cargo generate-lockfile --offline
args=(-- --locked --no-default-features --lib -p bald-route)
cd "$out"
for run in before after; do
    # Run the original frontend with a separate, cold Cargo target as oracle.
    (cd "$tree" && CARGO_TARGET_DIR="$out/$run/target" \
        "$charon" cargo --preset=aeneas --sysroot default --no-doc-comments \
        --ullbc --dest "$out/$run" "${args[@]}")
    frontend --ullbc --dest "$out" "${args[@]}"
    cmp "$run/bald_route.ullbc" bald_route.ullbc
    control_program "$aeneas" "$out/manifest" bald-route
    mv Control_bald_route.lean "$run/"
    if [[ $run == before ]]; then
        sed -i 's/17/123/' "$tree/dep/src/lib.rs"
    fi
done
members=$(ar t "$(find "$CARGO_TARGET_DIR" -name 'libbald_route-*.rlib')")
if [[ $members == *.o* ]]; then
    echo "Selected library still contains object code" >&2
    exit 1
fi
if cmp -s before/Control_bald_route.lean after/Control_bald_route.lean; then
    echo "Dependency change missing from control program" >&2
    exit 1
fi
