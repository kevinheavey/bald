"""Build and replay two versioned diamond graphs on each production ELF target."""
import argparse
from pathlib import Path
import struct
import subprocess
import tempfile

from link_probe import build_probe


def write_object(path, target, definitions, imports):
    """Emit ELF32/64 ET_REL using the GNU .symver convention for data."""
    machine, w, be, flags, rel, _, absolute, _, _ = target
    small = w == 4
    word = "I" if small else "Q"
    eh, sh = (52, 40) if small else (64, 64)
    strings = bytearray(1)
    syms = bytearray(16 if small else 24)
    rows = bytearray()
    data = bytearray()
    shnames = b"\0.data\0.rela.data\0.rel.data\0.symtab\0.strtab\0.shstrtab\0"

    def pack(fmt, *args):
        return struct.pack((">" if be else "<") + fmt, *args)

    def symbol(name, index, value, size):
        off = len(strings)
        strings.extend(name.encode() + b"\0")
        syms.extend(pack("IIIBBH", off, value, size, 17, 0, index) if small
                    else pack("IBBHQQ", off, 17, 0, index, value, size))

    for name, payload in definitions:
        symbol(name, 1, len(data), w)
        data.extend(pack(word, payload))
    for i, (name, addend) in enumerate(imports):
        symbol(name, 0, 0, 0)
        info = ((len(definitions)+i+1) << (8 if small else 32)) | absolute
        bits = addend % (256**w)
        inplace = rel or machine == 42
        rows.extend(pack(word*2, len(data), info))
        if not rel:
            rows.extend(pack(word, 0 if inplace else bits))
        data.extend(pack(word, bits if inplace else 0))

    content = bytearray(eh)
    headers = bytearray(sh)

    def section(name, kind, payload, link=0, info=0, stride=0, attrs=0):
        content.extend(bytes(-len(content) % w))
        headers.extend(pack("II"+word*4+"II"+word*2, shnames.index(name), kind, attrs,
                            0, len(content), len(payload), link, info, w, stride))
        content.extend(payload)

    section(b".data", 1, data, attrs=3)
    section(b".rel.data" if rel else b".rela.data", 9 if rel else 4,
            rows, 3, 1, w*(2 if rel else 3), 0x40)
    section(b".symtab", 2, syms, 4, 1, 16 if small else 24)
    section(b".strtab", 3, strings)
    section(b".shstrtab", 3, shnames)
    content.extend(bytes(-len(content) % w))
    ident = b"\x7fELF" + bytes([w//4, be+1, 1])
    content[:eh] = pack("16sHHI"+word*3+"IHHHHHH", ident, 1, machine, 1,
                        0, 0, len(content), flags, eh, 0, 0, sh, 6, 5)
    path.write_bytes(content + headers)


def fixtures(linker, root, records, style="sysv", abi_objects=None):
    script = root / "versions"
    script.write_text("V1 {}; V2 {} V1;\n")
    for record in records:
        name, *values = record.split()
        target = list(map(int, values))
        dest = root / name
        dest.mkdir(exist_ok=True)
        flags = {"ArmBe": ["--be8"], "Ppc64V1": ["--flavor", "ld.bfd"]}.get(name, [])

        def link(soname, definitions, imports, libs, versioned=False):
            obj = dest / (soname + ".o")
            write_object(obj, target, definitions, imports)
            extra = ["--version-script", script] if versioned else []
            subprocess.run([linker, *flags, "-shared", f"--hash-style={style}", *extra,
                            "-soname", soname, "-o", dest / soname, obj,
                            *(abi_objects or {}).get(name, []), "--no-as-needed",
                            *(dest / lib for lib in libs)], check=True)

        link("leaf.so", [("leaf", 55)], [], [])
        for provider, payload in [("a.so", 11), ("b.so", 33)]:
            link(provider, [("item@V1", payload), ("item@@V2", payload+11)],
                 [("leaf", 3)], ["leaf.so"], True)
        for order in ["ab", "ba"]:
            link(order+".so", [("slots", 77)], [("item@V1", -7), ("item", 5)],
                 [letter+".so" for letter in order])


def run(linker, root):
    probe = root / "abi"
    build_probe(Path(__file__).with_name("dyn_abi_probe.rs"), probe,
                {"bald_elf_arch_dynamic", "bald_elf_types"})
    records = subprocess.check_output([probe], text=True)
    (root / "records").write_text(records)
    for style in ["sysv", "gnu", "both"]:
        fixtures(linker, root, records.splitlines(), style)
        subprocess.run(["lean", "-DwarningAsError=true", "--run",
                        "verification/DynPortableReplay.lean", root, style], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", required=True, type=Path)
    with tempfile.TemporaryDirectory() as directory:
        run(parser.parse_args().linker, Path(directory))
