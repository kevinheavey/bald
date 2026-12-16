"""Check both sides of a real ICF split against a fresh ELF and the source."""
import os
from pathlib import Path
import re
import subprocess

from link_history import assemble, require
from link_probe import build_probe
import link_stores

HERE = Path(__file__).resolve().parent
INPUTS = ("entry.o", "a.o", "b.o")


def body(name, value):
    # The second folded pair includes a relocated tail jump.
    return f"""
.section .text.{name},"ax",@progbits
.globl {name}
.type {name},@function
{name}:
{".cfi_startproc" if name == "solo" else ""}
mov ${value},%eax
{"jmp leaf" if name in ("a2", "b2") else "ret"}
{".cfi_endproc" if name == "solo" else ""}
.size {name},.-{name}
"""


def prepare(work, edited, value):
    names = ("a1", "b1", "a2", "b2", "solo")
    calls = "".join(f"call {n}\nadd %eax,%ebx\n" for n in names)
    assemble(work, "entry", f"""
.text
.globl _start
_start:
xor %ebx,%ebx
{calls}
mov %ebx,%edi
mov $60,%eax
syscall
.section .text.leaf,"ax",@progbits
.globl leaf
leaf: ret
.data
.globl addresses
addresses: .quad {','.join(names)}
""")
    for name in ("a", "b"):
        number = value if name == edited else 1
        code = body(name + "1", number) + body(name + "2", 2)
        if name == "a":
            code += body("solo", 10 + number)
        if number != 1:
            code += body("extra", 33)
        assemble(work, name, code)


def invoke(work, fresh, expected):
    out = "fresh" if fresh else "out"
    env = dict(os.environ, BALD_CACHE="0" if fresh else str(work / "cache"),
               BALD_INTERNAL_REPLACE_SPACING="0", DEBUGINFOD_URLS="")
    command = [work / "ld.lld", "--no-fork", "--threads=1", "--stats", "-static", "--eh-frame-hdr",
               "--no-incremental" if fresh else "--incremental", "--build-id=none", "-e", "_start",
               "-o", out, "--icf=all", *INPUTS]
    run = subprocess.run(command, cwd=work, env=env, capture_output=True, text=True, timeout=30)
    require(run.returncode == 0, run.stderr)
    require(subprocess.run([work / out], timeout=10).returncode == expected, "incorrect folded execution")
    fast = re.search(r"bald: (null|patch|replace)-link:", run.stderr)
    require(fast or re.search(r"bald:\s+write:", run.stderr), run.stderr)
    return fast[1] if fast else "full", run.stderr


def history(root, edited, linker, observer):
    ordinary, observed = root / "ordinary", root / "observed"
    for work, program in ((ordinary, linker), (observed, observer)):
        work.mkdir(parents=True)
        (work / "ld.lld").symlink_to(program)
    for i, value in enumerate((1, 5, 6, 1)):
        expected = value + 1 + 4 + 10 + (value if edited == "a" else 1)
        prepare(ordinary, edited, value)
        for name in INPUTS:
            src, dest = ordinary / name, observed / name
            if not dest.exists() or src.read_bytes() != dest.read_bytes():
                dest.write_bytes(src.read_bytes())
        route, _ = invoke(ordinary, False, expected)
        require(route == ("full" if i == 0 else "replace"), f"unexpected fold route {route}")
        actual, log = invoke(observed, False, expected)
        require(actual == route, "observer changed fold route")
        require(invoke(ordinary, True, expected)[0] == "full", "missing full comparison")
        snap = root / str(i)
        snap.mkdir()
        for name in (*INPUTS, "out", "fresh", "cache", "cache.elf-folds"):
            data = (ordinary / name).read_bytes()
            if name in (*INPUTS, "out"):
                require((observed / name).read_bytes() == data, f"observer changed {name}")
            (snap / name).write_bytes(data)
        for record in observed.glob("obs-stores-*"):
            record.rename(snap / record.name)
        require(log.count("BALD_QUEUE ") == int(route == "replace"), "missing or extra mapped queue")
        events = [s for s in log.splitlines() if s.startswith("BALD_PLACE ")]
        (snap / "decisions").write_text("".join(s + "\n" for s in events))
        yield str(snap)


def check(root, linker, observer, scan):
    root.mkdir()
    probe = root / "probe"
    build_probe(HERE / "link_fold_probe.rs", probe, {"bald_elf_replace_folds", "bald_par"})
    for edited in ("a", "b"):
        paths = list(history(root / edited, edited, linker, observer))
        link_stores.check([f"{'full' if i == 0 else 'replace'} {path}/out {path}/fresh {path}"
                           for i, path in enumerate(paths)], scan)
        subprocess.run(["lean", "-DwarningAsError=true", "--run", HERE / "LinkFoldReplay.lean", *paths],
                       check=True)

        for path in map(Path, paths):
            with (path / "queries").open("w") as output:
                subprocess.run([probe, path / "cache"], stdout=output, check=True)
        subprocess.run(["lean", "-DwarningAsError=true", "--run", HERE / "LinkFoldIndexReplay.lean", *paths],
                       check=True)
