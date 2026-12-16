"""Compare lifecycle schedules against glibc, including actual PIE startup."""

import argparse
import ctypes as ct
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile


LOADER = os.environ.get("BALD_FREESTANDING_LOADER", "/lib64/ld-linux-x86-64.so.2")


def hook(c):
    return f"""
.text
hook_{ord(c)}:
push ${ord(c)}
mov %rsp,%rsi
mov $1,%eax
mov $1,%edi
mov $1,%edx
syscall
pop %rax
ret
"""


def assembly(chars, pie):
    body = "".join(map(hook, chars))
    if pie:
        return body + f"""
.section .preinit_array,"aw",@preinit_array
.balign 8
.quad hook_{ord(chars[0])}
.quad hook_{ord(chars[1])}
.text
.globl _start
_start:
call *%rdx
mov $60,%eax
xor %edi,%edi
syscall
"""
    return body + f"""
.globl _init,_fini
.hidden _init,_fini
.set _init,hook_{ord(chars[0])}
.set _fini,hook_{ord(chars[5])}
.section .init_array,"aw",@init_array
.balign 8
.quad hook_{ord(chars[1])}
.quad hook_{ord(chars[2])}
.section .fini_array,"aw",@fini_array
.balign 8
.quad hook_{ord(chars[3])}
.quad hook_{ord(chars[4])}
"""


def build(linker, base, packed):
    base.mkdir()

    def link(label, chars, deps, pie=False):
        obj = base / f"{label}.o"
        subprocess.run(["as", "--64", "-o", obj], input=assembly(chars, pie),
                       text=True, check=True)
        out = base / f"lifecycle_{label}.so"
        args = [linker, "--hash-style=both", "-z", "now", "-rpath", "$ORIGIN",
                "-o", out, obj]
        if packed:
            args.extend(["-z", "pack-relative-relocs"])
        if pie:
            args.extend(["-pie", "-dynamic-linker", LOADER])
        else:
            args.extend(["-shared", "-soname", out.name, "-init", "_init", "-fini", "_fini"])
        subprocess.run([*args, "--no-as-needed", *deps], check=True)
        tags = subprocess.check_output(["readelf", "-dW", out], text=True)
        if ("(RELR)" in tags) != packed or ("(RELA)" in tags) == packed:
            raise RuntimeError("lifecycle relocation packing differs from the requested mode")
        return out

    leaf = link("leaf", "ABCDEF", [])
    left = link("left", "GHIJKL", [leaf])
    right = link("right", "MNOPQR", [leaf])
    main = link("main", "STUVWX", [left, right])
    pie = link("pie", "YZ", [main], True)
    return pie, main, right, left, leaf


def capture(main):
    rt = ct.CDLL(None)
    rt.dlopen.argtypes = [ct.c_char_p, ct.c_int]
    rt.dlopen.restype = ct.c_void_p
    rt.dlclose.argtypes = [ct.c_void_p]
    rt.dlerror.restype = ct.c_char_p
    stack = []
    for action in "++--+-":
        if action == "+":
            handle = rt.dlopen(os.fsencode(main), os.RTLD_NOW)
            if not handle:
                raise RuntimeError(rt.dlerror())
            stack.append(handle)
        elif rt.dlclose(stack.pop()):
            raise RuntimeError(rt.dlerror())
        os.write(1, b"|")


def manifest(name, files, expected):
    path = files[0].parent / (name + ".manifest")
    lines = [name, expected]
    for i, file in enumerate(files):
        # Compare by callback label. The runtime may choose another load
        # bias, so rebase each object in its own synthetic address range.
        bias = (i + 1) * 0x10000000
        labels = subprocess.check_output(["nm", "-n", file], text=True)
        names = [f"{bias + int(addr, 16)}:{n}" for addr, n in re.findall(
            r"^([0-9a-f]+) [tT] hook_(\d+)$", labels, re.M)]
        lines.append(" ".join([str(file), str(bias), *names]))
    path.write_text("\n".join(lines) + "\n")
    return path


def corrupt(path, tag, value):
    raw = bytearray(path.read_bytes())
    headers = subprocess.check_output(["readelf", "-SW", path], text=True)
    dyn = int(re.search(r"\] \.dynamic\s+DYNAMIC\s+\S+\s+(\S+)", headers)[1], 16)
    for i in range(dyn, len(raw), 16):
        key, = struct.unpack_from("<Q", raw, i)
        if key == 0:
            break
        if key == tag:
            struct.pack_into("<Q", raw, i + 8, value)
            out = path.with_suffix(f".{tag}.so")
            out.write_bytes(raw)
            return out
    raise RuntimeError("fixture missing dynamic tag")


def run(linker, base):
    manifests = []
    env = {k: v for k, v in os.environ.items() if not k.startswith("LD_")}
    for packing in (False, True):
        pie, main, *deps = build(linker, base / str(packing), packing)
        startup = subprocess.check_output([pie], text=True, env=env)
        opened = subprocess.check_output([sys.executable, __file__, "--capture", main],
                                         text=True, env=env)
        manifests += [
            manifest("startup", [pie, main, *deps], startup),
            manifest("reopen", [main, *deps], opened),
            manifest("preinit", [pie, main, *deps], "preinit outside executable"),
            manifest("size", [corrupt(main, 27, 15), *deps], "invalid lifecycle array"),
            manifest("address", [corrupt(main, 12, 1), *deps], "nonexecutable callback"),
        ]
    subprocess.run(["lean", "-DwarningAsError=true", "--run",
                    "verification/DynLifecycleReplay.lean", *manifests], check=True)
    print(f"Checked {len(manifests)} lifecycle manifests")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--linker", type=Path)
    mode.add_argument("--capture", type=Path)
    args = parser.parse_args()
    if args.capture:
        capture(args.capture)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            run(args.linker, Path(tmp))
