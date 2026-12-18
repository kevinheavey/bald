#!/usr/bin/env bash
# Generate Lean from the workspace with the fork, then verify the contracts
# also used by the standalone Lean proofs and native replay probes.
set -euo pipefail
if (( $# != 1 )); then
    echo "usage: $0 PATH_TO_BUILT_AENEAS_FORK" >&2
    exit 2
fi
root=$(cd "$(dirname "$0")/.." && pwd)
fork=$(cd "$1" && pwd)
pin=0c545fb7a47d82a6e5a6c6ae80f190308e9e4c65
if [[ $(git -C "$fork" rev-parse HEAD) != "$pin" ||
      $(git -C "$fork/charon" rev-parse HEAD) != "$(tail -1 "$fork/charon-pin")" ]]; then
    echo "Expected kevinheavey/aeneas at $pin and its pinned Charon" >&2
    exit 1
fi
cd "$fork/backends/lean"
unset LEAN_PATH
libs=$(lake env printenv LEAN_PATH)
lean="$(lean --print-prefix)/bin/lean"
"$lean" --version | grep -F 'version 4.36.0,'
export RUSTUP_TOOLCHAIN=nightly-2026-11-25
export LD_LIBRARY_PATH="$(rustc --print sysroot)/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
rustc -vV | grep -Fx 'host: x86_64-unknown-linux-gnu'
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cd "$out"
export CARGO_TARGET_DIR="${AENEAS_CARGO_TARGET_DIR:-$out/cargo}"
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0
# Include non-inline methods from dependencies in the metadata read by Charon.
unset CARGO_ENCODED_RUSTFLAGS
export RUSTFLAGS=-Zalways-encode-mir
v="$root/verification"
src="$v/aeneas"
aeneas="$fork/bin/aeneas"
charon="$fork/charon/bin/charon"
export LEAN_PATH="$out:$libs"
export lean
compile() {
    "$lean" -DwarningAsError=true -o "${1%.lean}.olean" "$1"
}
export -f compile

frontend() (
    cd "$root"
    "$charon" cargo --preset=aeneas --sysroot default --no-doc-comments "$@"
)

# Check the full emitted programs as well as their event languages. This
# catches e.g. a changed file offset at an otherwise identical call site.
control() {
    local crate pk alias pattern args manifest="$src/control/publication.txt"
    local -a packages=()
    mapfile -t packages < <(awk 'NF && !/^#/ { print "bald-" $1 }' "$manifest" | LC_ALL=C sort -u)
    args=()
    for crate in "${packages[@]}"; do args+=(-p "$crate"); done
    frontend --ullbc --dest "$out" -- --locked --no-default-features --lib "${args[@]}"
    for crate in "${packages[@]}"; do
        args=()
        while read -r pk alias pattern; do
            if [[ bald-$pk == "$crate" ]]; then
                args+=(-control-function "$alias=$pattern")
            fi
        done <"$manifest"
        "$aeneas" -backend lean -lean-control -dest . "${args[@]}" "${crate//-/_}.ullbc"
    done
    sha256sum Control_bald_*.lean > control.sha256
    diff -u "$src/control/control.sha256" control.sha256
    cp "$src/control/"*.lean "$v"/Link{Dispatch,Transaction,Partial,Rollback,Mapped}Mir.lean .
    printf '%s\n' Control_bald_*.lean Observe.lean Link*Mir.lean |
        xargs -P 3 -n 1 bash -ec 'compile "$1"' _
    for table in Dispatch Transaction Publication; do
        "$lean" -DwarningAsError=true --run "$table.lean"
    done
}

binding() {
    frontend --no-code-duplication --start-from crate::select --include bald_resolve_types \
        --include bald_input_types --include bald_elf_types --dest-file "$out/select.llbc" \
        -- --locked -p bald-resolve-binding --lib --no-default-features
    "$aeneas" -backend lean -all-computable -no-progress-bar -sequential -abort-on-error \
        -strict-joins -dest . select.llbc
    # NamePtr is an opaque identity. No read or conversion is modeled.
    # The theorem quantifies over that identity and requires its preservation.
    grep -Fxq 'axiom bald_global_name.NamePtr : Type' Select.lean
    sed -i 's/^axiom bald_global_name.NamePtr : Type$/structure bald_global_name.NamePtr where\n  addr : Std.Usize/' Select.lean
    cp "$v/LinkBindingMir.lean" "$src/LinkBindingRefines.lean" .
    if grep -nE '(^|[[:space:]])(axiom|opaque|sorry|admit|native_decide)\b' Select.lean LinkBinding*.lean; then
        echo "Unexpected declaration in symbol binding proof" >&2
        exit 1
    fi
    compile Select.lean
    compile LinkBindingMir.lean
    compile LinkBindingRefines.lean | tee binding.log
    grep -Fxq "'LinkBinding.Extracted.ordinary' depends on axioms: [propext, Classical.choice, Quot.sound]" binding.log
}

control
binding
