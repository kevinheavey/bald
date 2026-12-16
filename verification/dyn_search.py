"""Compare path choices and live relocations in distinct dlmopen namespaces."""

import argparse
import ctypes as ct
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from dyn_native import loaded, sections


ROOT = """
.text
.globl dyn_path_probe
dyn_path_probe:
jmp dyn_path_read@PLT
"""
MIDDLE = """
.text
.globl dyn_path_read
dyn_path_read:
mov dyn_path_value@GOTPCREL(%rip), %rax
mov (%rax), %eax
ret
"""


def leaf(value):
    return f".data\n.globl dyn_path_value\ndyn_path_value: .quad {value}\n"


def build(linker, base, case):
    root = base / case
    root.mkdir()
    lib = root / "lib"
    lib.mkdir()
    env = root / "env"
    env.mkdir()

    def link(path, text, deps=(), dirs=None, old=False, soname=True, version=False):
        obj = root / "input.o"
        subprocess.run(["as", "--64", "-o", obj], check=True, input=text, text=True)
        cmd = [linker, "-shared", "--hash-style=both", "-z", "now", "-o", path, obj]
        if soname:
            cmd += ["-soname", path.name if soname is True else soname]
        if version:
            script = root / "versions.map"
            script.write_text("V1 { global: dyn_path_value; };\n")
            cmd.append(f"--version-script={script}")
        if dirs:
            cmd += ["--disable-new-dtags" if old else "--enable-new-dtags", "-rpath", dirs]
        subprocess.run([*cmd, "--no-as-needed", *deps], check=True)

    main = root / "main.so"
    a = lib / "bald_search_a.so"
    b = lib / "bald_search_b.so"
    if case == "aliases":
        hard, sym = lib / "hard.so", lib / "sym.so"
        link(hard, leaf(0))
        link(sym, leaf(0))
        link(main, MIDDLE.replace("dyn_path_read", "dyn_path_probe"),
             [hard, sym], "$ORIGIN/lib", soname=False)
        hard.unlink()
        sym.unlink()
        link(b, leaf(43), soname=False)
        os.link(b, hard)
        sym.symlink_to(b.name)
        return main, "-", 43
    if case == "versioned":
        # The replacement's SONAME differs from the requested filename
        # recorded in both DT_NEEDED and the Verneed provider field.
        link(a, leaf(0), version=True)
        link(main, MIDDLE.replace("dyn_path_read", "dyn_path_probe"), [a], "$ORIGIN/lib")
        a.unlink()
        link(b, leaf(47), version=True)
        a.symlink_to(b.name)
        return main, "-", 47
    if case == "direct":
        link(a, leaf(0), soname="$ORIGIN/lib/bald_search_b.so")
        link(main, MIDDLE.replace("dyn_path_read", "dyn_path_probe"), [a])
        a.unlink()
        link(b, leaf(45))
        return main, "-", 45

    link(b, leaf(83 if case == "second" else 23))
    link(env / b.name, leaf(64))
    link(a, MIDDLE, [b], "${ORIGIN}" if case == "runpath" else None)
    old = case != "runpath" and case != "missing"
    link(main, ROOT, [a], "$ORIGIN/absent:$ORIGIN/lib", old)
    if case == "missing":
        return main, "-", 0
    if case in ("rpath", "runpath"):
        return main, str(env), 23 if old else 64
    return main, "-", 83 if case == "second" else 23


def capture(specs):
    rt = ct.CDLL(None)
    rt.dlmopen.argtypes = [ct.c_long, ct.c_char_p, ct.c_int]
    rt.dlmopen.restype = ct.c_void_p
    rt.dlerror.restype = ct.c_char_p
    rt.dlsym.argtypes = [ct.c_void_p, ct.c_char_p]
    rt.dlsym.restype = ct.c_void_p
    for main, env, value in specs:
        paths = {}
        for path in sorted(main.parent.rglob("*.so")):
            stat = path.stat()
            paths.setdefault((stat.st_dev, stat.st_ino), []).append(path)
        # LM_ID_NEWLM. Keep all handles open to exercise simultaneous
        # namespaces containing different files with the same SONAME.
        handle = rt.dlmopen(-1, os.fsencode(main), os.RTLD_NOW)
        biases = {}
        if value == 0:
            if handle or b"bald_search_b.so: cannot open" not in rt.dlerror():
                raise RuntimeError("RUNPATH unexpectedly inherited")
            lines = ["reject", str(main), env, "-"]
        else:
            if not handle:
                raise RuntimeError(rt.dlerror())
            probe = rt.dlsym(handle, b"dyn_path_probe")
            if not probe or ct.CFUNCTYPE(ct.c_int)(probe)() != value:
                raise RuntimeError(f"wrong binding in {main}")
            objects = list(loaded(ct.CDLL(None, handle=handle)))
            lines = ["accept", str(main), env, " ".join(str(p) for p, _ in objects)]
            for path, bias in objects:
                stat = path.stat()
                biases[stat.st_dev, stat.st_ino] = bias
                headers = sections(path)
                for section, offset in [(".got", 0), (".got.plt", 24)]:
                    if section in headers and (section != ".got.plt" or ".rela.plt" in headers):
                        addr = headers[section][0] + offset
                        word = ct.c_uint64.from_address(bias + addr).value
                        lines.append(f"word {bias} {addr} {word}")
        for key, names in reversed(paths.items()):
            lines.append(" ".join(map(str, [*key, biases.get(key, 0), *names])))
        (main.parent / "manifest").write_text("\n".join(lines) + "\n")


def run(linker, directory):
    cases = [build(linker, directory, label) for label in
             ("first", "second", "aliases", "direct", "versioned", "missing", "rpath", "runpath")]
    for group in (cases[:6], cases[6:7], cases[7:]):
        env = {k: v for k, v in os.environ.items() if not k.startswith("LD_")}
        if group[0][1] != "-":
            env["LD_LIBRARY_PATH"] = group[0][1]
        args = [str(x) for spec in group for x in spec]
        subprocess.run([sys.executable, __file__, "--capture", *args], env=env, check=True)
    subprocess.run(["lean", "-DwarningAsError=true", "--run",
                    "verification/DynSearchReplay.lean",
                    *(p.parent / "manifest" for p, _, _ in cases)], check=True)
    print("Verified eight dlmopen path and alias searches")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--linker", type=Path)
    mode.add_argument("--capture", nargs="+")
    args = parser.parse_args()
    if args.capture:
        values = iter(args.capture)
        capture([(Path(path), next(values), int(next(values))) for path in values])
    else:
        with tempfile.TemporaryDirectory() as tmp:
            run(args.linker, Path(tmp))
