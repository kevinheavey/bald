# Generate the control programs of a source tree. Source this file: the check
# (check-aeneas.sh) and the renumbering tool (renumber-aeneas-proofs.py) must
# produce the same bytes. Callers set $aeneas, $charon and $out, and run in $out.
# shellcheck shell=bash

# Charon needs MIR for non-inline methods, but never links the target libraries.
# Its explicit Cargo target keeps host build scripts and proc macros executable.
control_environment() {
    export RUSTUP_TOOLCHAIN=nightly-2026-11-25
    control_sysroot=$(rustc --print sysroot) || return
    local host
    host=$(rustc --print host-tuple) || return
    if [[ ! -d $control_sysroot/lib/rustlib/$host ]]; then
        echo "Missing $host libraries in $control_sysroot" >&2
        return 1
    fi
    LD_LIBRARY_PATH="$control_sysroot/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
    export LD_LIBRARY_PATH
    export CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0
    unset CARGO_ENCODED_RUSTFLAGS
    export RUSTFLAGS="-Zalways-encode-mir -Zno-codegen"
}

frontend() (
    cd "${tree:-$root}"
    # With --sysroot default the pinned driver overrides -Zno-codegen for
    # selected crates. Its Miri mode honors metadata-only builds. Supply the
    # very same Rust sysroot explicitly so Charon never builds or picks up
    # a different standard library. Host tools still need code generation.
    CHARON_MIRI_SYSROOTS="$control_sysroot" \
        "$charon" cargo --preset=aeneas --sysroot miri --no-doc-comments "$@"
)

control_program() {
    local aeneas=$1 manifest=$2 crate=$3 pk alias pattern
    local -a args=()
    while read -r pk alias pattern; do
        if [[ bald-$pk == "$crate" ]]; then
            if [[ $alias == @* ]]; then
                args+=(-control-layout "${alias:1}=$pattern")
                continue
            fi
            # Boolean graphs include the typed writes as well.
            if [[ $alias == '?'* ]]; then
                alias=${alias:1}
                args+=(-control-boolean "$alias")
            elif [[ $alias == +* ]]; then
                alias=${alias:1}
                args+=(-control-data "$alias")
            fi
            # A source fragment narrows the path before the fork checks uniqueness.
            if [[ $pattern == *' @'* ]]; then
                args+=(-control-source "$alias=${pattern#* @}")
                pattern=${pattern%% @*}
            fi
            args+=(-control-function "$alias=$pattern")
        fi
    done <"$manifest"
    "$aeneas" -backend lean -lean-control -dest . "${args[@]}" "${crate//-/_}.ullbc"
}
export -f control_program

# control_programs TREE [PACKAGE...]: the programs whose digests are recorded,
# for all packages in TREE's manifests or only the given ones.
control_programs() {
    local tree=$1 crate manifest="$out/selected.txt"
    shift
    local -a packages=("$@") args=()
    cat "$tree/verification/aeneas/control/"*.txt >"$manifest"
    if (( ${#packages[@]} == 0 )); then
        mapfile -t packages < <(awk 'NF && !/^#/ { print "bald-" $1 }' "$manifest" | LC_ALL=C sort -u)
    fi
    local exact_pid=
    for crate in "${packages[@]}"; do
        if [[ $crate != bald-shard-exact ]]; then
            args+=(-p "$crate")
            continue
        fi
        # The byte-exact reference is a standalone Rust module. Extract it in parallel
        # with the workspace Cargo ULLBC pass since it does not share CARGO_TARGET_DIR.
        (
            rustc --crate-name bald_arithmetic --crate-type lib --edition 2024 -Zalways-encode-mir \
                --emit=metadata=libbald_arithmetic.rmeta "$tree/crates/bald-arithmetic/src/lib.rs"
            "$charon" rustc --preset=aeneas --sysroot default --ullbc --no-doc-comments \
                --dest-file "$out/bald_shard_exact.ullbc" -- --crate-name bald_shard_exact \
                --crate-type lib --edition 2024 --extern bald_arithmetic=libbald_arithmetic.rmeta \
                "$tree/verification/dyn_shard_exact.rs"
        ) &
        exact_pid=$!
    done
    local status=0
    if (( ${#args[@]} )); then
        frontend --ullbc --dest "$out" -- --locked --no-default-features --lib "${args[@]}" || status=$?
    fi
    if [[ -n $exact_pid ]]; then wait "$exact_pid" || status=$?; fi
    if (( status != 0 )); then
        return "$status"
    fi
    # Each package writes its own Control_bald_*.lean file.
    printf '%s\n' "${packages[@]}" |
        xargs -P "${LEAN_NUM_THREADS:-3}" -n 1 bash -ec 'control_program "$@"' _ "$aeneas" "$manifest"
}

# patch_programs TREE MANIFEST PACKAGE...: the programs of a patch manifest.
# Their digests are not recorded.
patch_programs() {
    local tree=$1 manifest=$2 crate
    shift 2
    local -a args
    for crate in "$@"; do
        args=()
        if [[ $crate == bald-input-cache-patch ]]; then
            args=(--include bald_input_cache_fingerprint::PatchBlobView)
        fi
        frontend --ullbc "${args[@]}" --dest-file "$PWD/${crate//-/_}.ullbc" \
            -- --locked --no-default-features --lib -p "$crate"
        control_program "$aeneas" "$tree/verification/aeneas/control/$manifest" "$crate"
    done
}

# Say how to repair proofs whose block and local numbers moved, and fail.
renumber_hint() {
    cat >&2 <<EOF

The generated control programs changed. If only their block or local numbers
moved, do not edit the proofs by hand. Run
    scripts/renumber-aeneas-proofs.py $fork $*
It updates the numbers and digests, and lists what needs a decision.
EOF
    return 1
}
