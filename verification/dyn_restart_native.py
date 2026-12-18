"""Compile the production replay conditions in a Rust probe and compare linked archives."""

import argparse
import shutil
import subprocess
import tempfile
from pathlib import Path

from link_probe import HERE, build_probe


def probe(tmp):
    # Include the two expressions verbatim in Rust. Aeneas handles all
    # translation to Lean, including the branches containing these tests.
    engine = (HERE.parent / "crates/bald-resolve-extract/src/engine.rs").read_text()
    for name, start in [
        ("lld", "ld_lld && chosen.lld_conflict()"),
        ("gnu", "!ld_lld && !chosen.in_order()"),
    ]:
        (line,) = (
            line.strip()
            for line in engine.splitlines()
            if line.strip().startswith("if " + start)
        )
        if not line.endswith(" {"):
            raise ValueError(f"unexpected {name} retry condition")
        (tmp / f"{name}.rs").write_text(line[3:-2])
    shutil.copy(HERE / "dyn_restart_probe.rs", tmp / "probe.rs")
    crates = {
        "bald_input_name",
        "bald_input_types",
        "bald_par",
        "bald_resolve_extract_chosen",
        "bald_resolve_extract_queue",
        "bald_resolve_extract_types",
        "bald_resolve_extract_worklist",
        "bald_resolve_lazy_table",
        "bald_resolve_types",
    }
    build_probe(tmp / "probe.rs", tmp / "probe", crates)
    with (tmp / "results").open("w") as f:
        subprocess.run([tmp / "probe"], check=True, stdout=f)


def links(tmp, linker):
    import itertools

    # A demands B and C. B also defines C weakly. Resolving A when
    # both providers have been read can suppress an apparent need for C.
    def assemble(obj, contents):
        subprocess.run(
            ["as", "--64", "-o", obj], cwd=tmp, input=contents, text=True, check=True
        )

    assemble("root.o", ".data\n.quad a\n")
    commands = []
    # The second cycle has an earlier pending C that a recursive load
    # of B through D can satisfy in one step.
    for cycle, bodies in enumerate(
        [
            [".quad b,c", ".weak c\nc: .quad d", ".quad 42", ".quad b"],
            [".quad c,d", ".weak c\nc: .quad d", ".quad 42", ".quad b"],
        ]
    ):
        for i, text in enumerate(bodies):
            body = f".data\n.globl marker_{i},{'abcd'[i]}\nmarker_{i}: .quad {i}\n{'abcd'[i]}: {text}\n"
            assemble(f"{i}.o", body)
        for i, order in enumerate(itertools.permutations(range(4))):
            arc = f"lib{24 * cycle + i}.a"
            subprocess.run(
                ["ar", "crs", arc, *(f"{j}.o" for j in order)], cwd=tmp, check=True
            )
            for mode in ["ld.bfd", "ld.lld"]:
                for source, roots in [
                    ("<internal>", ["-u", "a"]),
                    ("root.o", ["root.o"]),
                ]:
                    prefix = f"{24 * cycle + i}-{mode}-{len(roots)}"
                    command = [linker, "--flavor", mode, "-shared", *roots, arc]
                    for reporter in [False, True]:
                        args = [f"--why-extract={prefix}.why"] if reporter else []
                        subprocess.run(
                            [*command, *args, "-o", f"{prefix}.{int(reporter)}.so"],
                            cwd=tmp,
                            check=True,
                        )
                    commands.append(f"{prefix} {mode} {arc} {source} {cycle}")
    (tmp / "cases").write_text("\n".join(commands) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        probe(tmp)
        links(tmp, args.linker.resolve())
        subprocess.run(
            [
                "lean",
                "-DwarningAsError=true",
                "--run",
                HERE / "DynRestartReplay.lean",
                tmp,
            ],
            check=True,
        )


if __name__ == "__main__":
    main()
