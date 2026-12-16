"""Compare GNU regular and thin preparation, offsets and member selection with Lean."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from link_probe import HERE, artifacts


def probe(tmp):
    # Use only the archive crate and its dependencies.
    run = subprocess.run(["cargo", "build", "--locked", "--lib", "-p", "bald-input-archive",
                          "--message-format=json-render-diagnostics"], check=True,
                         cwd=HERE.parent, stdout=subprocess.PIPE, text=True)
    events = [x for x in map(json.loads, run.stdout.splitlines()) if x["reason"] == "compiler-artifact"]
    names = {"bald_input_archive", "bald_input_load", "bald_input_storage", "bald_par", "rayon"}
    libs, deps = artifacts(names, events=events)
    args = ["rustc", "--edition=2024", "-Cstrip=debuginfo", *(f"-Ldependency={p}" for p in sorted(deps))]
    for name, lib in libs.items():
        args.extend(["--extern", f"{name}={lib}"])
    subprocess.run([*args, HERE / "dyn_thin_probe.rs", "-o", tmp / "probe"], check=True)


def rewrite(data, wide, shuffled):
    """Change the word width and/or interleave definitions from different offsets."""
    size = int(data[56:66])
    n = int.from_bytes(data[68:72], "big")
    names = data[72+n*4:68+size].split(b"\x00")
    width = 8 if wide else 4
    change = (width-4)*(n+1)
    order = list(range(n))
    if shuffled:
        order = order[::2] + order[1::2]
    def word(x):
        return x.to_bytes(width, "big")
    offsets = [int.from_bytes(data[72+i*4:76+i*4], "big") for i in order]
    payload = word(n) + b"".join(word(x+change) for x in offsets)
    payload += b"".join(names[i]+b"\x00" for i in order)
    payload = payload.ljust(size+change, b"\x00")
    label = b"/SYM64/" if wide else b"/"
    return (data[:8]+label.ljust(16)+data[24:56]+str(len(payload)).encode().ljust(10)
            +b"`\n"+payload+data[68+size:])


def build(tmp, linker):
    def run(*cmd, source=None):
        subprocess.run(cmd, cwd=tmp, input=source, text=True, check=True)

    folder = tmp / "lib"
    folder.mkdir()
    files = ["a.o", "alpha/shared.o", "second/shared.o", "very long member name.o",
             "unreferenced.o", "common.o"]
    # Two duplicate basenames, a cycle, a weak undefined reference, a
    # separately forced COMMON, and a member with an odd physical size.
    for i, ref in enumerate([2, 3, 1, 2, 0, 4]):
        path = folder / files[i]
        path.parent.mkdir(exist_ok=True)
        asm = (f".data\n.globl marker_{i},s{i}\nmarker_{i}: .quad {100+i}\n"
               f"s{i}: .quad s{ref}\n")
        if i == 0:
            asm += ".weak s4\n.quad s4\n"
        if i in (1, 2):
            asm += ".weak shared\nshared: .quad 9\n"
        if i == 5:
            asm += ".comm shared_common,8,8\n"
        run("as", "--64", "-o", path, source=asm)
        if i == 3:
            path.write_bytes(path.read_bytes()+b"\x00")

    src = ["lib/"+x for x in files]
    archives = []
    for tool, tag in [("ar", "gnu"), ("llvm-ar", "llvm")]:
        for thin in (False, True):
            name = f"{tag}-{'thin' if thin else 'normal'}.a"
            run(tool, "crsT" if thin else "crs", "lib/"+name, *src)
            archives.append(name)
            if tool == "ar":
                for wide, shuffled in [(True, False), (False, True), (True, True)]:
                    variant = f"map{int(wide)}{int(shuffled)}-"+name
                    (folder / variant).write_bytes(rewrite((folder/name).read_bytes(), wide, shuffled))
                    archives.append(variant)
                bare = name[:-2]+"-bare.a"
                run(tool, "crST" if thin else "crS", "lib/"+bare, *src)
                archives.append(bare)
    # GNU ar stores a nested offset in /name-offset:origin fields.
    run("ar", "crsT", "lib/nested.a", "lib/gnu-normal.a")
    archives.append("nested.a")
    # Omission of the final alignment byte is accepted by the production reader.
    run("ar", "crs", "lib/odd.a", *src[:4])
    b = (folder / "odd.a").read_bytes()
    assert b.endswith(b"\n")
    (folder / "odd.a").write_bytes(b[:-1])
    archives.append("odd.a")
    (tmp / "files").write_text("\n".join(src+["lib/gnu-normal.a"])+"\n")
    (tmp / "archives").write_text("\n".join(archives)+"\n")
    run(tmp / "probe", *("lib/"+a for a in archives))
    cases = []
    for name in archives:
        for mode in ["ld.bfd", "ld.lld"]:
            if mode == "ld.bfd" and name.endswith("-bare.a"):
                continue
            for key in ["s0", "s2", "whole", "shared_common"]:
                if key == "shared_common" and name == "odd.a":
                    continue
                output = f"out{len(cases)}.so"
                flags = ["--whole-archive"] if key == "whole" else ["-u", key]
                run(linker, "--flavor", mode, "-shared", "-o", output, *flags, "lib/"+name)
                cases.append(f"{output} {mode} {key} {name}")
    (tmp / "cases").write_text("\n".join(cases)+"\n")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--linker", type=Path, required=True)
    linker = ap.parse_args().linker.resolve()
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        probe(tmp)
        build(tmp, linker)
        subprocess.run(["lean", "-DwarningAsError=true", "--run", HERE / "DynThinReplay.lean",
                        tmp], check=True)


if __name__ == "__main__":
    main()
