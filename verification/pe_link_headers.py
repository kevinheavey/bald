#!/usr/bin/env python3
"""Compare what random options put into the headers of a PE file.

One small program is linked with a few options about headers, some of them given twice, some in the `.drectve` section
of its object. LLD, Bald and the Lean linker must take the command or refuse it together, and every file must be right for
the command (`PeLinkMeaningReplay`). The arguments are the number of commands and the seed of the first.
"""

from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile

LEAN = Path(os.environ["LEAN_PATH"])
LLD, BALD = Path(os.environ["LLD_DIR"]), Path(os.environ["BALD_DIR"])
TARGETS = {"x64": ("x86_64", "i386pep", "x86_64-w64-mingw32-ld"), "x86": ("i686", "i386pe", "i686-w64-mingw32-ld"), "arm64": ("aarch64", "arm64pe", None)}
NUMBERS = ("0x200000", "1048576", "0x10000", "0200000", "0x300000", "0X2000")


def sizes(rnd):
    """The Lean linker refuses to commit more than is reserved, which other linkers take."""
    return rnd.choice(NUMBERS) + (f",{rnd.choice(('0x1000', '4096', '010000', '0x800'))}" if rnd.random() < .5 else "")


def version(rnd):
    return rnd.choice(("5", "6", "10", "6.1", "5.02", "4.0", "10.0"))


def microsoft(rnd, machine):
    """An option of lld-link."""
    case = rnd.choice((str, str.upper, str.lower))
    switch = rnd.choice(("dynamicbase", "highentropyva", "nxcompat", "tsaware", "allowbind", "allowisolation", "largeaddressaware", "fixed"))
    no = rnd.choice(("", ":no", ":NO"))
    return rnd.choice(("/", "-")) + rnd.choice((
        case("stack") + ":" + sizes(rnd), case("heap") + ":" + sizes(rnd),
        case("subsystem") + ":" + rnd.choice(("console", "windows", "native", "posix", "CONSOLE")) + rnd.choice(("", "," + version(rnd))),
        case("version") + ":" + version(rnd), case("osversion") + ":" + version(rnd),
        case("base") + ":" + rnd.choice(("0x10000000", "0x400000", "0x20000000", "65536")),
        case("align") + ":" + rnd.choice(("4096", "0x2000", "65536")), case("filealign") + ":" + rnd.choice(("512", "0x1000", "1024")),
        "noseh", case(switch) + no, case(switch) + no, case(switch) + no))


def gnu(rnd, machine, bfd):
    """An option of ld.lld or GNU ld, as words."""
    pick = rnd.random()
    if pick < .5:
        switches = ["dynamicbase", "disable-dynamicbase", "nxcompat", "tsaware", "no-seh"]
        if bfd:
            switches += ["no-bind", "no-isolation", "disable-reloc-section", "enable-reloc-section"]
        else:
            switches += ["disable-nxcompat", "disable-tsaware", "disable-reloc-section", "enable-reloc-section"]
        if machine != "x86":
            switches += ["high-entropy-va", "disable-high-entropy-va"]
        if machine == "x86" or not bfd:
            switches += ["large-address-aware"]
        if machine == "x86" and bfd:
            switches += ["disable-large-address-aware"]
        return ["--" + rnd.choice(switches)]
    name, value = rnd.choice((
        ("stack", sizes(rnd)), ("heap", sizes(rnd)), ("subsystem", rnd.choice(("console", "windows", "native")) + rnd.choice(("", ":" + version(rnd)))),
        ("image-base", rnd.choice(("0x10000000", "0x400000", "0x20000000"))), ("section-alignment", rnd.choice(("4096", "0x2000"))),
        ("file-alignment", rnd.choice(("512", "0x1000"))),
        *((f"{part}-{what}-version", rnd.choice("4567")) for part in ("major", "minor") for what in ("os", "image", "subsystem"))))
    return [f"--{name}={value}"] if rnd.random() < .5 else ["--" + name, value]


def objects(where, machine, style):
    """An object without directives, and those with one."""
    mark = "_" if machine == "x86" else ""
    options = [None] + (["/stack:0x400000", "/stack:0x400000,0x3000", "/subsystem:windows", "/subsystem:windows,5.1", "/subsystem:console,6.2"]
                        if style == "microsoft" else [])
    made = []
    for i, option in enumerate(options):
        source = f".globl {mark}start\n{mark}start:\n ret\n" + (f'.section .drectve,"yn"\n .ascii " {option}"\n' if option else "")
        if machine == "x86":
            source += ".def @feat.00\n.scl 3\n.type 0\n.endef\n.set @feat.00, 1\n"
        (where / f"{machine}{style}{i}.s").write_text(source)
        name = f"{machine}{style}{i}.o"
        kind = "pc-windows-msvc" if style == "microsoft" else "w64-mingw32"
        subprocess.run(["clang", f"--target={TARGETS[machine][0]}-{kind}", "-c", f"{machine}{style}{i}.s", "-o", name], cwd=where, check=True)
        made.append((name, option))
    return made


def definition(rnd, style):
    """A module definition file about the headers. GNU ld puts an image at 0 if asked, where Windows loads none."""
    bases = ("0x10000000", "0x30000000", *(() if style == "ld" else ("0",)))
    lines = [f"{rnd.choice(('NAME', 'LIBRARY'))} some " + rnd.choice(("", f"BASE={rnd.choice(bases)}"))]
    for line in (f"STACKSIZE {sizes(rnd)}", f"HEAPSIZE {sizes(rnd)}", f"VERSION {version(rnd)}"):
        if rnd.random() < .4:
            # GNU ld does not read this prefix.
            lines.append(line.replace("0X", "0x"))
    return "\n".join(lines) + "\n"


def attempt(seed, root, inputs):
    rnd = random.Random(seed)
    machine = rnd.choice(tuple(TARGETS))
    style = rnd.choice(("microsoft", "ld.lld", "ld"))
    emulation, bfd = TARGETS[machine][1:]
    if style == "ld" and bfd is None:
        style = "ld.lld"
    asked = definition(rnd, style) if rnd.random() < .3 else None
    if asked:
        (root / f"{seed}.def").write_text(asked)
    name, directive = rnd.choice(inputs[machine, "microsoft" if style == "microsoft" else "gnu"])
    dll, count = rnd.random() < .3, rnd.randint(1, 4)
    if style == "microsoft":
        args = [*(microsoft(rnd, machine) for _ in range(count)), *(["/dll"] if dll else [])]
        rnd.shuffle(args)
        if not directive and not any("subsystem" in a.lower() for a in args):
            args.append("/subsystem:console")
        args = [name, "/entry:start", *args, *([f"/def:{seed}.def"] if asked else [])]
        programs = {"lld": [LLD / "lld-link"], "bald": [BALD / "lld-link"], "lean": [root / "lean/lld-link"]}
        called, out = "lld-link", "/out:"
    else:
        args = [w for _ in range(count) for w in gnu(rnd, machine, style == "ld")]
        args = ["-m", emulation, "-e", ("_" if machine == "x86" else "") + "start", *args, *(["--shared"] if dll else []), name, *([f"{seed}.def"] if asked else [])]
        programs = {"lld": [LLD / "ld.lld"] if style == "ld.lld" else [bfd], "bald": [BALD / style], "lean": [root / "lean" / style]}
        called, out = style, "-o"
    faults, linked = [], {}
    for who, program in programs.items():
        file = f"{seed}.{who}.exe"
        last = [out + file] if out == "/out:" else [out, file]
        done = subprocess.run([*map(str, program), *args, *last], cwd=root, capture_output=True, text=True)
        linked[who] = done.returncode == 0
        if done.returncode:
            continue
        # GNU ld exports what it should not from a DLL without exports.
        if who == "lld" and style == "ld" and dll:
            continue
        check = subprocess.run([LEAN / "PeLinkMeaningReplay", file, called, *args, *last], cwd=root, capture_output=True, text=True)
        if check.returncode:
            faults.append(f"{who}: {(check.stderr + check.stdout).strip().splitlines()[-1][:200]}")
        for path in root.glob(f"{seed}.{who}.*"):
            path.unlink()
    if len(set(linked.values())) > 1:
        faults.append("linked by " + " ".join(k for k, v in linked.items() if v))
    line = " ".join(args) + (f"   [{directive}]" if directive else "") + (f"   {asked!r}" if asked else "")
    return faults, f"{seed} {called} {line}", all(linked.values())


def main():
    count, first = int(sys.argv[1]) if len(sys.argv) > 1 else 300, int(sys.argv[2]) if len(sys.argv) > 2 else 1
    with tempfile.TemporaryDirectory() as folder:
        root = Path(folder)
        (root / "lean").mkdir()
        for name in ("lld-link", "ld.lld", "ld"):
            (root / "lean" / name).symlink_to((LEAN / "PeLinkMain").resolve())
        inputs = {(m, s): objects(root, m, s) for m in TARGETS for s in ("microsoft", "gnu")}
        with ThreadPoolExecutor(os.cpu_count()) as pool:
            results = list(pool.map(lambda seed: attempt(seed, root, inputs), range(first, first + count)))
    kinds = Counter()
    for faults, line, _ in results:
        for fault in faults:
            kinds[fault.split("exe:")[-1][:90]] += 1
            print(f"{fault}\n    {line}")
    print(f"{count} commands, {sum(ok for *_, ok in results)} linked by all, {sum(bool(f) for f, *_ in results)} with differences")
    for kind, n in kinds.most_common():
        print(f"{n:5} {kind}")
    return bool(kinds)


if __name__ == "__main__":
    sys.exit(main())
