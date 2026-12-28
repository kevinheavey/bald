"""Run python3 verification/driver_post_material.py [AENEAS].

Check both Cargo modes of the functional translation and ULLBC windows.
LEAN_PATH, if supplied, must provide DriverRouteEvidenceArgs and LinkEvaluate.
"""
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from proof_mir import check

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SRC = HERE / "aeneas"
MANIFEST = SRC / "control/driver-post-material.manifest"
POLICY = ["DriverPostPolicy" + s for s in
          ("Cases", "", "Args", "Control", "Caller", "Resolution", "Moves", "Controls", "Bridge", "Witness")]
MATERIAL = ["DriverPostMaterial" + s for s in
            ("Cases", "", "Caller", "Prepare", "Bridge", "Controls")]


def pages(text, count):
    """Account for the complete interval between setup and use.

    Search the unabridged normal statements, including sources, drops and
    call operands. Ignore lifetime parameters such as '_12. Fail closed
    on missing pages. The endpoints themselves are proved in Lean.
    """
    blocks = []
    for page in range(count):
        marker = f"private def blocks0_{page} : Program := #[\n"
        check(text.count(marker) == 1, f"missing or ambiguous page {page}")
        rows = text.split(marker)[1].splitlines()[:16]
        check(len(rows) == 16 and rows[-1].endswith("]"), f"incomplete page {page}")
        for row in rows:
            check(row.startswith(("  some ⟨", "  none")), f"unknown statement at {len(blocks)}")
            blocks.append(row)
    return blocks


def occurrences(blocks, local, start, stop):
    return [i for i in range(start, stop + 1) for _ in re.finditer(rf"(?<![\w'])_{local}\b", blocks[i])]


def check_locals(text, checked):
    blocks = pages(text, 31)
    for local, start, stop in [(12, 1, 460), (334 if checked else 333, 178, 469)]:
        uses = occurrences(blocks, local, start, stop)
        check(uses == [start, stop], f"unexpected _{local} occurrences {uses}")
    for pc in (178, 460, 461, 462, 463, 464, 467, 468, 469, 490):
        check(".drop " not in blocks[pc], f"drop on selected path at {pc}")


def prepare_locals(text, checked):
    # Use the entire function, including the last short page.
    program, end, _ = text.partition("def fn_prepare : Program :=")
    check(end and program.count("private def blocks0_") == 72, "unexpected prepare pages")
    blocks = pages(program, 71)
    marker = "private def blocks0_71 : Program := #[\n"
    check(program.count(marker) == 1, "missing final page")
    blocks.extend(program.split(marker)[1].splitlines())
    check(len(blocks) == 1139, "unexpected prepare block count")
    for local, expected in [(39, [19]), (216, [109, 168, 1043])]:
        writes = [i for i, row in enumerate(blocks)
                  for _ in re.finditer(rf'\.(?:assign|call) "_{local}"', row)]
        check(writes == expected, f"unexpected writes to _{local}: {writes}")
    offset = 0 if checked else 1
    ctor = (f'.assign "_{1188-offset}" "bald_elf_driver_state::PreparedLink {{ '
            f'lld_symbol_names: move _{1193-offset},')
    check(blocks[821].count(ctor) == 1, "lost insertion field of PreparedLink")
    # capture, Default, optional complete and the move into PreparedLink.
    uses = occurrences(blocks, 134, 0, 821)
    check(uses == [78, 80, 558, 821], f"unexpected _134 occurrences {uses}")


def extra_borrow(test, text, local, page):
    marker = f"private def blocks0_{page} : Program := #[\n  some ⟨["
    mutant = text.replace(marker, marker + f'.assign "_700" "&mut _{local}", ', 1)
    try:
        test(mutant)
    except ValueError as exc:
        check(f"unexpected _{local} occurrences" in str(exc), str(exc))
    else:
        raise ValueError(f"accepted extra borrow of _{local}")


def controls(out, checked):
    finish = (out / "Control_bald_elf_finish.lean").read_text()
    prepare = (out / "Control_bald_elf_prepare.lean").read_text()
    check_locals(finish, checked)
    prepare_locals(prepare, checked)
    for local in (12, 334 if checked else 333):
        extra_borrow(lambda text: check_locals(text, checked), finish, local, 28)
    extra_borrow(lambda text: prepare_locals(text, checked), prepare, 134, 5)


def compile_proofs(out, catalog, checked, libs, reference):
    mode = "checked" if checked else "unchecked"
    controls(out, checked)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), str(reference), libs]))
    for name, module in [("elf-partial-policy", "ElfPartialPolicy"), ("symbol-insertion-names", "SymbolInsertionNames")]:
        shutil.copy(catalog / "elf" / mode / name / "clean" / f"{module}.lean", out)
    for module in POLICY + MATERIAL:
        shutil.copy(SRC / f"{module}.lean", out)
    generated = sorted(p.stem for p in out.glob("Control_bald_*.lean"))
    for module in [*generated, "ElfPartialPolicy", "SymbolInsertionNames", *POLICY, *MATERIAL]:
        result = subprocess.run(["lean", "-DwarningAsError=true", "-o", f"{module}.olean", f"{module}.lean"],
                                env=env, cwd=out, text=True, stdout=subprocess.PIPE)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        if module in MATERIAL and module != "DriverPostMaterialCases":
            check("depends on axioms:" in result.stdout or "does not depend on any axioms" in result.stdout,
                  f"missing axiom report from {module}")
        for line in result.stdout.splitlines():
            if "depends on axioms:" in line:
                check(re.fullmatch(r".*depends on axioms: \[(propext|Classical[.]choice|Quot[.]sound)"
                                   r"(, (propext|Classical[.]choice|Quot[.]sound))*\]", line), line)
    print(f"{mode} materialization, caller, preparation and controls passed", flush=True)


def main():
    fork = (Path(sys.argv[1]) if len(sys.argv) > 1 else Path.home() / "aeneas").resolve()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        catalog = work / "inputs"
        subprocess.run([sys.executable, "scripts/check-crates-aeneas.py", "--format", "elf", "--keep", catalog,
                        fork, "elf-partial-policy", "symbol-insertion-names"], cwd=ROOT, check=True)
        libs = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                       cwd=fork / "backends/lean", text=True).strip()
        reference = os.getenv("LEAN_PATH")
        if not reference:
            ref = work / "reference"
            ref.mkdir()
            reference = str(ref)
            subprocess.run([sys.executable, "../scripts/compile-lean.py", "--deps", "DriverRouteEvidenceArgs",
                            "LinkEvaluate"], cwd=HERE, env=dict(os.environ, LEAN_PATH=reference), check=True)
        for flag in ("true", "false"):
            out = work / flag
            out.mkdir()
            subprocess.run(["bash", "-ec", """
                root=$1; out=$2; fork=$3; manifest=$4
                source "$root/scripts/aeneas-control.sh"
                charon=$fork/charon/bin/charon
                control_environment
                cd "$out"
                mapfile -t packages < <(cut -d' ' -f1 "$manifest" | sort -u)
                args=()
                for pkg in "${packages[@]}"; do args+=(-p "bald-$pkg"); done
                frontend --ullbc --exclude bald_par::ParIteratorExt --dest "$out" -- --locked --no-default-features --lib "${args[@]}"
                for pkg in "${packages[@]}"; do control_program "$fork/bin/aeneas" "$manifest" "bald-$pkg"; done
            """, "material", ROOT, out, fork, MANIFEST], check=True,
                env=dict(os.environ, CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=flag, CARGO_PROFILE_DEV_OVERFLOW_CHECKS=flag,
                         CARGO_TARGET_DIR=str(Path(os.getenv("CARGO_TARGET_DIR", tmp)) / f"cargo-{flag}")))
            compile_proofs(out, catalog, flag == "true", libs, reference)


if __name__ == "__main__":
    main()
