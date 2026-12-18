"""Cross-link one ordinary data DSO for every Bald ELF target."""
import argparse
from pathlib import Path
import struct
import subprocess
import tempfile

from link_probe import build_probe


def object_file(machine, width, be, flags, rel, absolute):
    """An exported array points to a local word +3, then an import -7."""
    w = width
    small = w == 4
    endian = ">" if be else "<"
    word = "I" if small else "Q"
    names = b"\0local\0external\0slots\0"
    shnames = b"\0.data\0.rela.data\0.rel.data\0.symtab\0.strtab\0.shstrtab\0"

    def pack(fmt, *args):
        return struct.pack(endian + fmt, *args)

    def symbol(name, info, index, value, size):
        offset = names.index(name)
        if small:
            return pack("IIIBBH", offset, value, size, info, 0, index)
        return pack("IBBHQQ", offset, info, 0, index, value, size)

    syms = bytes(16 if small else 24)
    syms += symbol(b"local", 1, 1, 2*w, w)
    syms += symbol(b"external", 17, 0, 0, 0)
    syms += symbol(b"slots", 17, 1, 0, 3*w)
    data = bytearray()
    rows = bytearray()
    for site, sym, addend in [(0, 1, 3), (w, 2, -7)]:
        bits = addend % (1 << (8*w))
        # SH-4 ET_REL uses in-place addends even though the rows are RELA.
        inplace = rel or machine == 42
        data += pack(word, bits if inplace else 0)
        rows += pack(word*2, site, (sym << (8 if small else 32)) | absolute)
        if not rel:
            rows += pack(word, 0 if inplace else bits)
    data += pack(word, 0x12345678)

    eh, sh = (52, 40) if small else (64, 64)
    content = bytearray(eh)
    headers = bytearray(sh)

    def section(name, kind, payload, link=0, info=0, stride=0, attrs=0):
        content.extend(bytes(-len(content) % w))
        headers.extend(pack("II"+word*4+"II"+word*2, shnames.index(name), kind, attrs,
                            0, len(content), len(payload), link, info, w, stride))
        content.extend(payload)

    section(b".data", 1, data, attrs=3)
    section(b".rel.data" if rel else b".rela.data", 9 if rel else 4,
            rows, 3, 1, len(rows)//2, 0x40)
    section(b".symtab", 2, syms, 4, 2, len(syms)//4)
    section(b".strtab", 3, names)
    section(b".shstrtab", 3, shnames)
    content.extend(bytes(-len(content) % w))
    ident = b"\x7fELF" + bytes([w//4, be+1, 1])
    content[:eh] = pack("16sHHI"+word*3+"IHHHHHH", ident, 1, machine, 1,
                        0, 0, len(content), flags, eh, 0, 0, sh, 6, 5)
    return content + headers


def fixtures(linker, root, records):
    for record in records:
        name, *values = record.split()
        machine, width, be, flags, rel, _, absolute, _, _ = map(int, values)
        obj = root / f"{name}.o"
        obj.write_bytes(object_file(machine, width, be, flags, rel, absolute))
        flags = {"ArmBe": ["--be8"], "Ppc64V1": ["--flavor", "ld.bfd"]}.get(name, [])
        subprocess.run([linker, *flags, "-shared", "--hash-style=sysv", "-soname", "slots.so",
                        "-o", root / f"{name}.so", obj], check=True)


def target_records(root):
    probe = root / "abi"
    build_probe(Path(__file__).with_name("dyn_abi_probe.rs"), probe,
                {"bald_elf_arch_dynamic", "bald_elf_types"})
    return subprocess.check_output([probe], text=True)


def run(linker, root):
    records = target_records(root)
    fixtures(linker, root, records.splitlines())
    (root / "records").write_text(records)
    subprocess.run(["lean", "-DwarningAsError=true", "--run",
                    "verification/DynAbiReplay.lean", root], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", required=True, type=Path)
    with tempfile.TemporaryDirectory() as directory:
        run(parser.parse_args().linker, Path(directory))
