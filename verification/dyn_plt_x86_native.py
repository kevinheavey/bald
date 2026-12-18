"""Compare classic and split IBT stubs and check x86-64 reach."""
import argparse
from pathlib import Path
import re
import subprocess
import tempfile

from dyn_ifunc import sections
from proof_mir import ROOT, check


def reject_unreachable(linker, root, obj):
    code = ".plt : { *(.plt) } .plt.sec : { *(.plt.sec) } .text : { *(.text) }"
    data = ".got.plt : { *(.got.plt) } .dynamic : { *(.dynamic) }"
    script = root / "distant.ld"
    for low, high in ((code, data), (data, code)):
        script.write_text("SECTIONS { . = 0x10000; " + low + " . = 0x90000000; " + high + " }")
        for flags in ([], ["-z", "ibtplt"]):
            result = subprocess.run([linker, "--flavor", "ld.bfd", "-shared", *flags, "-T",
                                     script, "-o", root / "distant.so", obj],
                                    capture_output=True, text=True, timeout=15)
            check(result.returncode != 0 and "R_X86_64_PC32 out of range" in result.stderr,
                  result.stderr)
    print("Rejected four out-of-reach PLT and GOT layouts in Bald")


def fixture(linker, root):
    import struct
    cases = []
    for count in (1, 2, 29, 257):
        obj = root / "calls.o"
        names = [f"target_{i}" for i in range(count)]
        src = ".text\n.globl thunk\nthunk:\n" + "".join(f"call {name}@PLT\n" for name in names)
        subprocess.run(["as", "--64", "-o", obj], input=src + "ret\n", text=True, check=True)
        if count == 2:
            reject_unreachable(linker, root, obj)
        for ibt in (0, 1):
            for marked in (0, 1):
                path = root / f"{count}-{ibt}-{marked}.so"
                flags = (["-z", "ibtplt"] if ibt else []) + (["-z", "mark-plt"] if marked else [])
                subprocess.run([linker, "--flavor", "ld.bfd", "-shared", "-z", "lazy", *flags,
                                "--hash-style=both", "-o", path, obj], check=True)
                raw, s = path.read_bytes(), sections(path)
                tab = subprocess.check_output(["readelf", "-W", "--dyn-syms", path], text=True)
                number = dict((name, int(i)) for i, name in re.findall(
                    r"^\s*(\d+): .*? UND (target_\d+)$", tab, re.M))
                syms = [number[name] for name in names]
                bound = s[".plt.sec"] if ibt else s[".plt"]
                bases = [s[".plt"], bound, s[".got.plt"], s[".rela.plt"]]
                check([x[2] for x in bases] == [16+16*count, 16*count if ibt else 16+16*count,
                                                 24+8*count, 24*count], "section sizes")
                dyn, pos, size = s[".dynamic"]
                tags = dict(struct.iter_unpack("<QQ", raw[pos:pos+size]))
                check((tags[3], tags[23], tags[2], tags[20]) ==
                      (bases[2][0], bases[3][0], 24*count, 7), "dynamic tags")
                marked_tags = [tags.get(0x70000000+i) for i in (0, 1, 3)]
                check(marked_tags == ([bound[0], bound[2], 16] if marked else [None]*3),
                      "mark-plt tags")
                addrs = [section[k] for k in range(2) for section in bases]
                cases.append(" ".join(map(str, [path, ibt, marked, dyn, *addrs, *syms])))
    manifest = root / "cases"
    manifest.write_text("\n".join(cases))
    subprocess.run(["lean", "-DwarningAsError=true", "--run",
                    "verification/DynPltX86Replay.lean", manifest], cwd=ROOT, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        fixture(args.linker.resolve(), Path(directory))
