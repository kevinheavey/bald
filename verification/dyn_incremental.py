"""Compare incremental version tables with fresh links and the import probe."""

import argparse
import ctypes as ct
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from dyn_native import loaded, sections
from link_probe import build_probe


FRAME = """
.text
.globl dynfix
.type dynfix,@function
dynfix:
.cfi_startproc
ret
.cfi_endproc
.size dynfix,.-dynfix
.section .note.GNU-stack,"",@progbits
"""

NAMES = {"one": 1, "two": 2, "three": 3, "four": 2}


def assemble(work, name, src):
    subprocess.run(["as", "--64", "-o", name], input=src, text=True, cwd=work, check=True)


def provider(work):
    assembly = ".data\n"
    script = ""
    for i, name in enumerate(NAMES, start=1):
        assembly += f".globl {name}\n.type {name},@object\n{name}: .quad {i}\n"
    for v in sorted(set(NAMES.values())):
        symbols = " ".join(f"{name};" for name in NAMES if NAMES[name] == v)
        script += f"V{v} {{ global: {symbols} }};\n"
    assemble(work, "lib.o", assembly)
    (work / "spec").write_text(script)
    subprocess.run(["./ld.lld", "-shared", "-soname", "lib.so", "--hash-style=gnu",
                    "--no-incremental", "-o", "lib.so", "lib.o", "--version-script=spec"],
                   cwd=work, check=True)


def link(work, warm, args, *, flags=("-shared", "-soname", "app.so", "-z", "now")):
    env = dict(os.environ, BALD_CACHE=str(work / "cache") if warm else "0",
               BALD_INTERNAL_REPLACE_SPACING="0", DEBUGINFOD_URLS="")
    command = ["./ld.lld", *flags, "--eh-frame-hdr",
               "--hash-style=gnu", "--no-fork", "--threads=1", "--stats", "--build-id=none",
               "--incremental" if warm else "--no-incremental",
               "-o", "warm" if warm else "cold", "main.o", *args]
    result = subprocess.run(command, env=env, cwd=work, capture_output=True, text=True, check=True)
    fast = re.search(r"bald: (patch|replace|null)-link:", result.stderr)
    if fast:
        return fast[1], result.stderr
    if not re.search(r"bald:\s+write:", result.stderr):
        raise RuntimeError(result.stderr)
    return "full", result.stderr


def step(work, i, route, src, args):
    assemble(work, "main.o", src + FRAME)
    link(work, False, args)
    got, log = link(work, True, args)
    if got != route or (route == "full" and i and "declined:" not in log):
        raise RuntimeError(f"{work.name}/{i}: expected {route}\n{log}")
    for side in ("warm", "cold"):
        shutil.copyfile(work / side, work / f"{i}.{side}")
    with (work / "routes").open("a") as out:
        print(got, i, file=out)


def corrupt(work, i, label, section, offset, bit):
    path = work / f"{i}.warm"
    b = bytearray(path.read_bytes())
    b[sections(path)[section][1] + offset] ^= bit
    (work / label).write_bytes(b)
    with (work / "controls").open("a") as out:
        print(i, label, file=out)


def observe(path, names):
    """Run in a fresh process so a previous SONAME cannot hide a replacement."""
    root = ct.CDLL(str(path), mode=os.RTLD_NOW)
    provider = path.parent / "lib.so"
    scope = dict(loaded(root))
    if list(scope) != [path, provider]:
        raise RuntimeError(f"unexpected namespace: {scope}")
    slots = (ct.c_uint64 * len(names)).in_dll(root, "slots")
    print(scope[path], scope[provider], ct.addressof(slots) - scope[path])
    for i, name in enumerate(names):
        target = ct.c_uint64.in_dll(root, name)
        if slots[i] != ct.addressof(target) or target.value != list(NAMES).index(name) + 1:
            raise RuntimeError(f"{path} wrong binding for {name}")
        print(i * 8, name, f"V{NAMES[name]}", slots[i])


def live_manifest(work, i, names):
    for side in ("warm", "cold"):
        path = work / f"{i}.{side}"
        with (work / f"{i}.{side}.live").open("w") as out:
            subprocess.run([sys.executable, __file__, "--observe", path, *names],
                           env=dict(os.environ, LD_LIBRARY_PATH=str(work)),
                           stdout=out, check=True)


def imports(work, probe):
    provider(work)
    history = [("one",), ("one", "two"), ("one", "two", "four"), ("one", "two"),
               ("one", "three"), ("one", "two", "three"), ("one", "two"), ("one",), ("three",)]
    for i, names in enumerate(history):
        src = ".data\n.globl slots\n.type slots,@object\nslots: .quad " + ",".join(names) + "\n"
        if "two" in names:
            src = ".weak two\n" + src
        route = "full" if i in (0, len(history) - 1) else "replace"
        step(work, i, route, src, ["lib.so", "--no-as-needed"])
        live_manifest(work, i, names)
        if route == "replace":
            demands = [f"{'?' if n == 'two' else ''}{n}:V{NAMES[n]}" for n in names]
            subprocess.run([probe, f"{i-1}.warm", f"{i}.warm", *demands], cwd=work, check=True)
    corrupt(work, 1, "weak", ".gnu.version_r", 16 + 16 + 4, 2)
    corrupt(work, 4, "retired-index", ".gnu.version", 4, 7)
    corrupt(work, 5, "wrong-name", ".gnu.version", 4, 1)
    corrupt(work, 6, "wrong-hash", ".gnu.version_r", 16, 1)


def exports(work):
    for i, (version, route) in enumerate([("V2", "full"), ("V2", "patch"), ("V3", "full")]):
        text = f"V1 {{ global: foo; }}; {version} {{ global: foo; }} V1;\n"
        if i != 1:
            (work / "versions").write_text(text)
        step(work, i, route, f"""
.data
.globl old, new
old: .quad {i}
new: .quad 9
.symver old,foo@V1,remove
.symver new,foo@@{version},remove
""", ["--version-script=versions"])
    corrupt(work, 1, "hidden", ".gnu.version", 5, 128)
    corrupt(work, 2, "definition", ".gnu.version_d", 28 + 8, 1)


def main():
    if sys.argv[1:2] == ["--observe"]:
        observe(Path(sys.argv[2]), sys.argv[3:])
        return
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", required=True, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        probe = root / "probe"
        build_probe(Path(__file__).with_name("dyn_incremental_probe.rs"), probe,
                    {"bald_elf_replace_image", "bald_elf_replace_elf", "bald_elf_replace_dynsym", "rustc_hash"})
        for series in ("imports", "exports"):
            work = root / series
            work.mkdir()
            (work / "ld.lld").symlink_to(args.linker.resolve())
        with (root / "bare").open("w") as data:
            subprocess.run([probe, "--bare"], stdout=data, check=True)
        imports(root / "imports", probe)
        exports(root / "exports")
        subprocess.run(["lean", "-DwarningAsError=true", "--run",
                        "verification/DynIncrementalReplay.lean", root], check=True)
        print("Checked 12 version-table revisions, 18 live loads, 7 Rust requirement probes, 512 bare cases and 6 corruptions")


if __name__ == "__main__":
    main()
