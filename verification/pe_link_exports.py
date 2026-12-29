#!/usr/bin/env python3
"""Check what random DLLs export against the claim about whole PE links.

Options, definition files and directives of two objects ask for a few functions and variables, often several times by one name, with
numbers, without names, or in another DLL. Bald and the Lean linker must both be right for the command, or both refuse it. A few
links with a known answer say that the checker sees which request won. The arguments say how many random links there are, and the seed of the first.
"""

from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import random
import shutil
import subprocess
import sys
import tempfile

from pe_link_claim import BALD, CLANG, LEAN, LLD, MACHINES, verdict

FUNCTIONS, DATA = ("f", "g", "h", "k"), ("d", "e")
ERRORS = []


def request(rnd, number, comma, gnu):
    """A request as `/export` has it, or with spaces for a definition file."""
    name = rnd.choice((*FUNCTIONS, *DATA, "p", "q"))
    out = name
    if name in "pq" or rnd.random() < 0.35:
        # GNU ld can't read a number there.
        away = (*FUNCTIONS, *(() if gnu else ("#7",)))
        out += "=" + (rnd.choice((*FUNCTIONS, *DATA)) if rnd.random() < 0.8 else f"other.{rnd.choice(away)}")
    if rnd.random() < 0.35:
        out += f"{comma}@{rnd.choice((1, 2, 5, 9, 10, 300, number))}" + (f"{comma}NONAME" if rnd.random() < 0.35 else "")
    elif gnu and comma == " " and rnd.random() < 0.15:
        out += " NONAME"  # GNU ld makes up the number.
    return out + (f"{comma}DATA" if rnd.random() < 0.2 else "")


def command(work, rnd, machine, gnu, bfd):
    """Write files, and return the arguments that link them, without the output."""
    arch, emulation, _ = MACHINES[machine]
    compiler = [CLANG, f"--target={arch}-{'w64-mingw32' if gnu else 'pc-windows-msvc'}", "-ffreestanding", "-O1", "-ffunction-sections",
                "-fno-asynchronous-unwind-tables", "-c"]
    owner = {name: rnd.randrange(2) for name in (*FUNCTIONS, *DATA)}
    for i in range(2):
        out = []
        for name in (*FUNCTIONS, *DATA):
            if owner[name] != i:
                continue
            asked = "__declspec(dllexport) " if rnd.random() < 0.25 else ""
            call = rnd.choice(("", "", "__stdcall ", "__fastcall ")) if machine == "x86" else ""
            out.append(f"{asked}int {name} = {ord(name)};" if name in DATA else f"{asked}int {call}{name}(int x) {{ return x + {ord(name)}; }}")
        for j in range(rnd.choice((0, 0, 1, 2))):
            option = ("-export:" if gnu else "/export:") + request(rnd, 40 + 3 * i + j, ",", bfd)
            out.append(f'__asm__(".section .drectve,\\"yn\\"\\n.ascii \\" {option}\\"\\n.text");')
        if i == 0:
            out.append(f"int {'__stdcall ' if machine == 'x86' else ''}start(void *a, int b, void *c) {{ return 1; }}")
        (work / f"u{i}.c").write_text("\n".join(out) + "\n")
        subprocess.run([*compiler, f"u{i}.c", "-o", f"u{i}.o"], cwd=work, check=True)
    lines = [request(rnd, 20 + i, " ", bfd) for i in range(rnd.choice((0, 0, 1, 2, 4)))]
    if lines:
        title = "LIBRARY my.dll\n" if rnd.random() < 0.3 else ""
        (work / "x.def").write_text(f"{title}EXPORTS\n" + "\n".join(lines) + "\n")
    if gnu:
        return ["-m", emulation, "--shared", "-e", "_start@12" if machine == "x86" else "start", "u0.o", "u1.o", *(["x.def"] if lines else []),
                *(option for option, chance in (("--kill-at", .2), ("--export-all-symbols", .2), ("--gc-sections", .3)) if rnd.random() < chance),
                *(["--exclude-symbols", "f,d"] if rnd.random() < 0.1 else [])]
    return ["/dll", "/nodefaultlib", rnd.choice(("/noentry", "/entry:start")), "u0.o", "u1.o",
            *("/export:" + request(rnd, 20 + i, ",", bfd) for i in range(rnd.choice((0, 1, 1, 3)))), *(["/def:x.def"] if lines else []),
            *(["/safeseh:no"] if machine == "x86" else [])]


def link(work, name, linker, called, args, gnu):
    (work / name).mkdir()
    program = work / name / called
    program.symlink_to(Path(linker).resolve())
    output = f"{name}/out.dll"
    full = [*args, *(["-o", output] if gnu else [f"/out:{output}"])]
    made = subprocess.run([program, *full], cwd=work, env={**os.environ, "BALD_CACHE": "0", "BALD_INCREMENTAL": "0"}, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return verdict(work, output, called, full) if made.returncode == 0 else "refused", made.stdout[-300:].strip()


def one(item):
    root, seed = item
    rnd = random.Random(seed)
    work = root / str(seed)
    work.mkdir()
    machine = rnd.choice(("x64", "x64", "x86", "arm64"))
    called = rnd.choice(("lld-link", "lld-link", "link", "ld.lld", "ld"))
    if called == "ld" and machine == "arm64":
        called = "ld.lld"  # Nobody has a GNU ld for it.
    gnu = called in ("ld.lld", "ld")
    args = command(work, rnd, machine, gnu, called == "ld")
    results = {name: link(work, name, linker, called, args, gnu) for name, linker in (("bald", BALD / "ld.lld"), ("lean", LEAN / "PeLinkMain"))}
    bald, lean = results["bald"][0], results["lean"][0]
    # LLD and the Lean linker want the symbol of an export that a name in another DLL replaces. Bald, like Microsoft's linker, does not.
    if bald != lean and not (bald == "right" and lean == "refused" and "undefined symbol" in results["lean"][1]) or bald not in ("right", "refused"):
        text = "".join((work / name).read_text() for name in ("u0.c", "u1.c", "x.def") if (work / name).exists())
        ERRORS.append(f"seed {seed}, {called} {machine}: {results}\n  {' '.join(args)}\n{text}")
    else:
        shutil.rmtree(work)
    return called, bald.split(":")[0]


def known(work):
    """Links of LLD with several requests for `f`. Each file is right for its own command, and not for others."""
    (work / "a.c").write_text("int f(int x) { return x + 1; }\nint g(int x) { return x + 2; }\n"
                              '__asm__(".section .drectve,\\"yn\\"\\n.ascii \\" /export:f=g\\"\\n.text");\n')
    subprocess.run([CLANG, "--target=x86_64-pc-windows-msvc", "-O1", "-c", "a.c", "-o", "a.o"], cwd=work, check=True)
    base = ["/dll", "/noentry", "/nodefaultlib", "a.o"]
    # The object comes first, so that `f` is `g` in each of these.
    same, other = [["/export:f"], ["/export:f=f,@5"], []], ["/export:f=other.f"]
    for name, linker in (("lld", LLD / "lld-link"), ("bald", BALD / "lld-link")):
        for i, extra in enumerate([*same, other]):
            out = f"{name}{i}.dll"
            subprocess.run([linker, *base, *extra, f"/out:{out}"], cwd=work, check=True, env={**os.environ, "BALD_CACHE": "0"})
            if extra is other and name == "lld":
                continue
            for told in (*same, other, ["/export:h=f"]):
                good = told == extra or told in same and extra in same
                found = verdict(work, out, "lld-link", [*base, *told, f"/out:{out}"])
                if (found == "right") != good:
                    ERRORS.append(f"{name} with {extra}, checked with {told}: {found}")


def main():
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    first = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        (root / "known").mkdir()
        known(root / "known")
        with ThreadPoolExecutor(os.cpu_count()) as pool:
            found = Counter(pool.map(one, ((root, seed) for seed in range(first, first + count))))
    for called in sorted({f[0] for f in found}):
        print(f"{called}: { {verdict: n for (name, verdict), n in sorted(found.items()) if name == called} }")
    if sum(n for (_, verdict), n in found.items() if verdict == "right") < count // 2:
        ERRORS.append("too few links succeed")
    if ERRORS:
        sys.exit("\n".join(ERRORS) + f"\n{len(ERRORS)} errors")


if __name__ == "__main__":
    main()
