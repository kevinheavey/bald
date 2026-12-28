"""Check the serial post-resolution caller against PostEdit and PostApply.

Run python3 -B verification/driver_post_dispatch.py /path/to/aeneas.
An existing LEAN_PATH may supply the reference imports for DriverRouteEvidenceArgs.
"""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import tomllib

import driver_post_apply as apply
from proof_mir import ROOT, check

SRC = ROOT / "verification/aeneas"


# Anchor the named caller places independently of Charon's numbering.
# apply.verify checks the entire closure #18 and recovers atCall from it.
# These fingerprints cover the enclosing normal blocks, including the
# two initialization flags, the old-value drop and the residual operand.
WINDOWS = {
    "true": (382, 1508, 208, 0, "1fa066ed02ade3f9f92cd228c0a31c41ea3b65187c5cdbf8e15348d2bd8db8dd"),
    "false": (377, 1498, 201, 9, "1a25ec6f5d5ac5c4c491a7b6a2f8621a5636c5a8fbba0a00ceb711335e35d817"),
}


def serial(mir, flag):
    first, join, serial_reg, shift, digest = WINDOWS[flag]
    blocks = apply.blocks(mir, "finish_link_expanded")
    path = [first + n for n in range(5)] + [join] + [first + n for n in range(7, 11)]
    text = "\n".join(blocks[i] for i in path)
    check(hashlib.sha256(text.encode()).hexdigest() == digest, "serial caller MIR drift")
    decls = mir.split("fn finish_link_expanded(", 1)[1].split("    bb0:", 1)[0]
    check(f"debug serial => _{serial_reg};" in decls, "serial")
    for label, reg in [("par", 1), ("timer", 6), ("args", 112), ("discarded", 451 - shift),
                       ("resolution", 452 - shift), ("rank_plan", 647 - shift), ("replayed", 658 - shift),
                       ("apply_post_resolution", 673 - shift), ("icf_folds", 686 - shift)]:
        check(f"debug {label} => _{reg};" in decls, label)
    check("timer: copy _6" in blocks[first], "timer capture")
    check(f"= &mut _{673-shift};" in blocks[first + 4] and
          f"_1,); _{688-shift} = <" in blocks[first + 4], "FnMut receiver, par or result")
    check(f"as Try>::branch(move _{688-shift})" in blocks[first + 7], "result consumer")
    check("bald_args_elf::LayoutArgs).1: bool" in blocks[first + 15], "edit_stabs entry")
    check(apply.field_names("args-elf", "LayoutArgs")[1] == "gc_sections", "gc_sections")


def program(fork, work, flag):
    # Use exactly the control program and name selected by check-driver-post-edit.sh.
    subprocess.run(["bash", "-ec", """
        root=$PWD
        tree=$root
        source scripts/aeneas-control.sh
        charon=$1/charon/bin/charon
        control_environment
        export CARGO_PROFILE_DEV_OVERFLOW_CHECKS=$3 CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=$3
        export CARGO_TARGET_DIR="$2/charon" CARGO_BUILD_BUILD_DIR="$2/charon"
        cd "$2"
        frontend --ullbc --dest-file "$2/bald_elf_finish.ullbc" -- \
            --locked --no-default-features --lib -p bald-elf-finish
        control_program "$1/bin/aeneas" "$root/verification/aeneas/control/driver-post-edit.manifest" bald-elf-finish
    """, "post-dispatch", fork, work, flag], cwd=ROOT, check=True)


def lean(work, env, module, generated=False):
    src = work if generated else SRC
    result = subprocess.run(["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "-o", work / f"{module}.olean", f"{module}.lean"],
                            cwd=src, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    reports = re.findall(r"depends on axioms: \[(.*?)\]|does not depend on any axioms", result.stdout, re.S)
    count = (src / f"{module}.lean").read_text().count("#print axioms")
    check(len(reports) == count and all(not ax or set(re.split(r",\s*", ax)) <=
          {"propext", "Classical.choice", "Quot.sound"} for ax in reports), module)
    return count


def verify_mir(base, flag):
    with tempfile.TemporaryDirectory(dir=base) as scratch:
        mir = list(apply.extract(Path(scratch), apply.ENTRY["packages"], flag))
        apply.verify(*mir)
        serial(mir[-1], flag)


def main(fork):
    backend = fork / "backends/lean"
    subprocess.run(["scripts/check-aeneas-build.sh", fork], cwd=ROOT, check=True)
    subprocess.run(["scripts/check-lean-version.sh", backend / "lean-toolchain"], cwd=ROOT, check=True)
    pin = tomllib.loads((ROOT / "rust-toolchain.toml").read_text())["toolchain"]["channel"]
    version = subprocess.check_output(["rustc", "-V"], cwd=ROOT, text=True)
    check(version.split()[1] == pin, version)
    libs = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=backend, text=True).strip()
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(max_workers=1) as worker:
        base = Path(tmp).resolve()
        refs = os.getenv("LEAN_PATH")
        if not refs:
            refs = str(base)
            subprocess.run([sys.executable, ROOT / "scripts/compile-lean.py", "--deps", apply.ENTRY["reference"]],
                           env=dict(os.environ, LEAN_PATH=refs), cwd=SRC.parent, check=True)
        modes = ["true", "false"]
        pending = worker.submit(verify_mir, base, modes[0])
        for i, flag in enumerate(modes):
            pending.result()
            with tempfile.TemporaryDirectory(dir=base) as folder:
                work = Path(folder)
                env = dict(os.environ, LEAN_PATH=os.pathsep.join([folder, refs, libs]))
                program(fork, work, flag)
                # Only overlap the next fresh stable build with single-threaded
                # Lean. Join before starting another Charon/Cargo invocation.
                if i + 1 < len(modes):
                    pending = worker.submit(verify_mir, base, modes[i + 1])
                lean(work, env, "Control_bald_elf_finish", True)
                (work / "Mode.lean").write_text(
                    "import DriverPostEditGuards\nset_option maxRecDepth 8192\nset_option maxHeartbeats 4000000\n"
                    f"example : DriverPostEdit.checked = {flag} := rfl\n")
                modules = [*apply.ENTRY["modules"], "DriverPostEditGuards", "DriverPostEditFrame",
                           "DriverPostEditEntry", "DriverPostDispatch", "DriverPostDispatchRun",
                           "DriverPostDispatchControls"]
                total = sum(lean(work, env, name) for name in modules)
                lean(work, env, "Mode", True)
                print(f"overflow and debug assertions {flag}: {len(modules)} proof modules, {total} audits", flush=True)


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
