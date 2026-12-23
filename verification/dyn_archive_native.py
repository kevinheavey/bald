"""Build real archives and run the Lean verifier on their delivered ELF images."""
import argparse
from itertools import permutations
from pathlib import Path
import subprocess
import tempfile

from lean_replay import lean_command
from proof_mir import ROOT
from link_probe import build_probe


def run(linker):
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        order = (ROOT/"crates/bald-resolve-scan-order/src/lib.rs").read_text()
        probe = Path(__file__).with_name("dyn_archive_probe.rs").read_text()
        (work/"probe.rs").write_text(order+"\n"+probe)
        build_probe(work/"probe.rs", work/"probe",
                    {"bald_resolve_extract_types", "bald_resolve_group_growing", "rustc_hash"})
        with (work/"records").open("w") as output:
            subprocess.run([work/"probe"], stdout=output, check=True)
        bodies = {
            "root": ".globl _start; _start: call a",
            "empty": ".globl _start; _start: ret",
            "weak": ".globl _start; _start: ret; .data; .weak a; .quad a",
            "strong": ".globl anchor; anchor: call a",
            "tent": ".globl _start; _start: ret; .comm a,8,8",
            "data": ".data; .balign 8; .globl a; .type a,@object; a: .quad 3; .size a,8",
            "weakdef": ".weak a; .type a,@function; a: ret",
            "code": ".globl a; .type a,@function; a: ret",
            "a": ".globl a; .type a,@function; a: call b",
            "b": ".globl b; .type b,@function; b: call c",
            "c": ".globl c; .type c,@function; c: call d",
            "d": ".globl d; .type d,@function; d: call a",
            "dead": ".globl spare; spare: ret",
            "dual": ".globl a,b; a: ret; b: ret",
            "common": ".comm a,8,8",
        }
        for stem, body in bodies.items():
            source = f".text; {body}; .globl marker_{stem}; marker_{stem}: .byte 1\n"
            subprocess.run(["as", "--64", "-o", stem+".o"], cwd=work, input=source,
                           text=True, check=True)

        cases = []

        def archive(stem, members):
            path = stem+".a"
            subprocess.run(["ar", "rcsD", path, *(m+".o" for m in members)], cwd=work, check=True)
            return path

        for stem in bodies:
            archive(stem, [stem])

        def case(mode, args, shared=False):
            index = len(cases)
            cmd = ["--flavor", mode, "--threads=1", "--trace", "--why-extract=why"+str(index),
                   "-o", "out"+str(index)]
            cmd += ["-shared", "-soname", "lib.so"] if shared else ["-static", "-e", "_start"]
            args = args.split()
            proc = subprocess.run([linker, *cmd, *args], cwd=work, capture_output=True,
                                  timeout=20)
            if proc.returncode:
                raise RuntimeError((args, proc.stderr[:500]))
            (work / f"trace{index}").write_bytes(proc.stdout)
            cases.append(" ".join([mode, *args]))

        for i, perm in enumerate(permutations("abcd")):
            lib = archive(f"map{i}", [*perm, "dead"])
            group = " ".join(m+".a" for m in perm)
            for mode in ["ld.bfd", "ld.lld"]:
                case(mode, "root.o "+lib)
                case(mode, f"root.o --start-group {group} dead.a --end-group", shared=True)
            case("ld.lld", group+" root.o")
            case("ld.bfd", "root.o "+group, shared=True)
        archive("odd", ["c", "a"])
        archive("even", ["d", "b"])
        for mode in ["ld.bfd", "ld.lld"]:
            for argv in [
                "root.o --start-group even.a odd.a --end-group",
                "root.o --start-group odd.a even.a --end-group",
                "--start-group code.a root.o --end-group",
                "weak.o code.a",
                "weak.o strong.o code.a",
                "weak.o --whole-archive dead.a --no-whole-archive code.a",
                "empty.o -u a --start-group d.a c.a b.a a.a --end-group",
                "-u a empty.o weakdef.a code.a",
                "empty.o --whole-archive a.a --no-whole-archive b.a c.a d.a dead.a",
                "root.o weakdef.a code.a",
                "root.o code.a weakdef.a",
                "root.o dual.a b.a",
                "root.o common.a",
                "tent.o weakdef.a",
                "tent.o data.a",
                "tent.o code.a",
                "common.o weakdef.o data.a empty.o",
            ]:
                case(mode, argv)
        for opt in ["--fortran-common", "--no-fortran-common"]:
            for member in ["code", "data", "weakdef"]:
                case("ld.lld", f"{opt} tent.o {member}.a")
        for argv in ["--start-group data.a tent.o --end-group",
                     "--start-group weak.o data.a common.o --end-group",
                     "--start-group weak.o data.a common.o strong.o --end-group",
                     "--start-group weakdef.o data.a common.o empty.o --end-group",
                     "data.a tent.o"]:
            case("ld.bfd", argv)
        for member in ["data", "code"]:
            case("ld.lld", f"--fortran-common {member}.a tent.o")
        (work / "cases").write_text("\n".join(cases)+"\n")
        subprocess.run([*lean_command("DynArchiveReplay"), work], cwd=ROOT, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    run(parser.parse_args().linker.resolve())
