#!/usr/bin/env bash
# Usage: scripts/check-quiet-required.sh AENEAS_FORK NEW_OUTPUT_DIRECTORY
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
fork=$(realpath "$1")
mkdir "$2"
work=$(realpath "$2")
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}

scripts/check-crates-aeneas.py --format elf --clean-only --keep "$work/diag" "$fork" undefined-diagnose

# Separate roots and models, never mixed with the normal DsoSelectionPolicy module.
python3 - "$fork" "$work/policy" <<'PY'
import runpy
import shutil
import sys
from pathlib import Path

runner = runpy.run_path("scripts/check-crates-aeneas.py")
home = Path(sys.argv[2])
home.mkdir()
tools = runner["tools"](Path(sys.argv[1]))
name = "dso-selection-policy"
# The opaque visit_missing signature omits the continuation destructured
# by the translated nonempty arm. Give that site only failure at the
# expected tuple type. Formatting would recurse through its own instance.
# Neither model can produce a successful result.
models = runner["catalog"]("elf")[0][name]["models"] | {
    "core.fmt.Write.write_fmt.default": "fail",
    "required.visit_missing": (
        ": T1 → T2 → Bool → T3 → Result (Bool × T3 × Unit × (T3 → T3)) "
        ":= by intros; exact fail .undef"
    ),
}
crate = dict(
    roots=["crate::required::check", "crate::required::_::new", "crate::required::_::early"],
    include=[
        "bald_resolve_types::Global", "bald_resolve_types::Definition",
        "bald_dynamic::SharedObject", "bald_args_elf::ElfArgs",
        "bald_args_elf::_::is_relocatable", "bald_args_elf::OutputKind",
        "bald_args_elf::DynamicArgs",
    ],
    opaque=["bald_resolve_types::Resolution", "crate::required::explicit_header",
            "crate::required::visit_missing"],
    arbitrary=True, models=models, uses=[],
)
for flag in [True, False]:
    mode = runner["Mode"](flag, tools, home, home / "reference")
    cwd = mode.out / name / "opaque"
    mode.extract(name, crate, cwd)
    mode.translate(name, crate, cwd)

    # Replay the cargo command with only this crate copied, as in Mode.mutate.
    mutant = cwd.parent / "inverted"
    tree = mutant / "tree"
    copy = tree / "crates" / "bald-dso-selection-policy"
    shutil.copytree(Path("crates") / copy.name, copy)
    required = copy / "src" / "required.rs"
    src = required.read_text()
    guard = "if names.is_empty() {"
    if src.count(guard) != 1:
        raise ValueError("expected one empty required guard")
    required.write_text(src.replace(guard, "if !names.is_empty() {"))
    mode.extract(name, crate, mutant, tree)
    mode.translate(name, crate, mutant)
PY

(
    aeneas=$fork/bin/aeneas
    charon=$fork/charon/bin/charon
    source scripts/aeneas-control.sh
    control_environment
    tree=$root
    for mode in checked unchecked; do
        v=true
        if [[ $mode == unchecked ]]; then v=false; fi
        export CARGO_PROFILE_DEV_OVERFLOW_CHECKS=$v CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=$v
        out=$work/mir/$mode
        export CARGO_TARGET_DIR=$out/target
        mkdir -p "$out"
        frontend --ullbc --dest "$out" -- --locked --no-default-features --lib \
            -p bald-elf-finish-resolution -p bald-elf-finish
        (
            cd "$out"
            "$aeneas" -backend lean -lean-control -dest . \
                -control-function 'resolve=resolution::run' bald_elf_finish_resolution.ullbc
            "$aeneas" -backend lean -lean-control -dest . \
                -control-function 'finish=finish_link_expanded' bald_elf_finish.ullbc
        )
    done
)

libs=$(cd "$fork/backends/lean" && lake env printenv LEAN_PATH)
diag=$work/diag/elf
build() {
    local m
    for m in "$@"; do
        echo "$mode $m"
        lean -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
    done
}
for mode in checked unchecked; do
    out=$work/lean/$mode
    mkdir -p "$out"
    export LEAN_PATH=$out:$diag/$mode/undefined-diagnose/clean:$diag/modules:$diag/reference:$libs
    cp "$work/policy/$mode/dso-selection-policy/opaque/DsoSelectionPolicy.lean" "$out/DriverQuietRequiredImpl.lean"
    (cd "$out" && build DriverQuietRequiredImpl)
    (cd "$work/mir/$mode" && build Control_bald_elf_finish Control_bald_elf_finish_resolution)
    (cd verification/aeneas/control && build Observe)
    (
        cd verification/aeneas
        build DriverDiagnosticRoomTables DriverDiagnosticRoom DriverPositiveDiagCandidates \
            DriverPositiveDiag DriverPositiveDiagControls DriverQuietRequired \
            DriverQuietRequiredDiag DriverQuietRequiredControls
        lean -DwarningAsError=true -o "$out/DriverQuietRequiredControl.olean" \
            --run DriverQuietRequiredControl.lean "$mode"
    )
done

# Require a well-typed translation and rejection specifically at the check proof.
for mode in checked unchecked; do
    out=$work/inverted/$mode
    mkdir -p "$out"
    export LEAN_PATH=$out:$libs
    cp "$work/policy/$mode/dso-selection-policy/inverted/DsoSelectionPolicy.lean" "$out/DriverQuietRequiredImpl.lean"
    (cd "$out" && build DriverQuietRequiredImpl)
    if (cd verification/aeneas && lean -DwarningAsError=true DriverQuietRequired.lean) >"$out/log" 2>&1; then
        echo "accepted inverted required guard in $mode" >&2
        exit 1
    fi
    grep -q 'unsolved goals' "$out/log" && grep -q 'recovering_errors' "$out/log" || {
        cat "$out/log" >&2
        exit 1
    }
    echo "$mode rejected inverted required guard"
done
