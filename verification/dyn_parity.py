"""Ask Bald for COPY, TLS, IFUNC and lifecycle records in one link per ABI."""
import argparse
from pathlib import Path
import struct
import subprocess
import tempfile

from link_probe import build_probe


# e_machine to a branch relocation and an initial-exec GOT relocation.
# The observer models loader data, so no instruction stream runs here.
INPUTS = {
    62: (4, 22), 3: (4, 16), 183: (283, 541), 40: (28, 107),
    243: (19, 21), 258: (66, 87), 42: (161, 147), 22: (8, 43),
    21: (10, 88), 20: (18, 87), 43: (18, 67), 4: (13, 34),
}


GD = {62: 19, 3: 18, 183: 513, 40: 104, 243: 22, 258: 97, 42: 144, 22: 41,
      21: 79, 20: 79, 43: 56, 4: 25}
DESC = {62: 34, 3: 39, 183: 562, 40: 90, 243: 62, 258: 111}


def write_object(path, target, library, *, access_only=False):
    machine, w, be, flags, rel, _, absolute, _, _, _, irelative, *_ = target
    small = w == 4
    word = "I" if small else "Q"
    eh, sh = (52, 40) if small else (64, 64)
    strings = bytearray(1)
    names = bytearray(1)
    syms = bytearray(16 if small else 24)
    symbols = {}
    content = bytearray(eh)
    headers = bytearray(sh)

    def pack(fmt, *args):
        return struct.pack((">" if be else "<") + fmt, *args)

    def section(name, kind, payload, attrs=0, link=0, info=0, stride=0):
        idx = len(headers) // sh
        content.extend(bytes(-len(content) % w))
        headers.extend(pack("II"+word*4+"II"+word*2, len(names), kind, attrs, 0,
                            len(content), len(payload), link, info, w, stride))
        content.extend(payload)
        names.extend(name.encode() + b"\0")
        return idx

    def symbol(name, kind, index=0, value=0, size=0, hidden=False):
        symbols[name] = len(symbols)+1
        off = len(strings)
        strings.extend(name.encode() + b"\0")
        kind += 16
        syms.extend(pack("IIIBBH", off, value, size, kind, 2 if hidden else 0, index) if small
                    else pack("IBBHQQ", off, kind, 2 if hidden else 0, index, value, size))

    def rows(name, idx, records):
        data = bytearray()
        for p, op, sym in records:
            data.extend(pack(word*2, p, (symbols[sym] << (8 if small else 32)) | op))
            if not rel:
                data.extend(pack(word, 256**w - 4 if machine == 62 and op in (4, 22) else 0))
        section((".rel" if rel else ".rela")+name, 9 if rel else 4, data, 0x40, table,
                idx, w*(2 if rel else 3))

    text = bytearray(64)
    if machine == 21:
        text[:8] = pack("II", 0x48000001, 0x60000000)
    if machine == 40:
        text[:4] = pack("I", 0xebfffffe)
    if machine == 3 and library:
        text[5:8] = b"\x8d\x04\x1d"
        text[22:24] = b"\x8d\x83"
    code = section(".text", 1, text, 6)
    v1 = machine == 21 and flags == 1
    if access_only:
        # The live observer reads the GD and descriptor words from memory.
        # This input asks Bald to allocate them and prefixes the TLS block
        # with a marker so the real variable has a nonzero offset.
        section(".tdata", 1, pack(word, 98765), 0x403)
        symbol("thread", 6)
        if machine == 43:
            symbol("__tls_get_addr", 2, code, 48, hidden=True)
    elif library:
        data = section(".data", 1, pack(word*3, 0, 98765, 0), 3)
        tls = section(".tdata", 1, pack(word*2, 0, 3456), 0x403)
        section(".tbss", 8, bytes(2*w), 0x403)
        init = section(".init_array", 14, bytes(w), 3, stride=w)
        fini = section(".fini_array", 15, bytes(w), 3, stride=w)
        symbol("item", 1, data, 0, 2*w)
        symbol("thread", 6, tls, w, w)
        if machine == 43:
            symbol("__tls_get_addr", 2, code, 48)
        if v1:
            opd = section(".opd", 1, pack("6Q", 0, 0, 33, 0, 0, 44), 3)
            symbol("choose", 10, opd)
            symbol("hook", 2, opd, 24)
            symbol("resolver_code", 2, code)
            symbol("hook_code", 2, code, 32)
        else:
            symbol("choose", 10 if irelative else 2, code)
            symbol("hook", 2, code, 32)
        if irelative:
            symbol("private_choose", 10, opd if v1 else code, 0, hidden=True)
    else:
        pre = section(".preinit_array", 16, bytes(w), 3, stride=w)
        refs = section(".rodata", 1, bytes(w), 2)
        symbol("_start", 2, code)
        if v1:
            opd = section(".opd", 1, bytes(3*w), 3)
            symbol("pre_hook", 2, opd)
        symbol("item", 1)
        symbol("thread", 6)
        symbol("choose", 2)
    table = section(".symtab", 2, syms, 0, len(headers)//sh+1, 1, 16 if small else 24)
    section(".strtab", 3, strings)
    if library:
        tls_access = [(8, GD[machine], "thread")]
        # glibc 2.41 has no RISC-V TLSDESC relocation handler.
        if machine in DESC and (not access_only or machine != 243):
            tls_access.append((24, DESC[machine], "thread"))
        rows(".text", code, tls_access)
    if library and not access_only:
        if v1:
            rows(".opd", opd, [(0, absolute, "resolver_code"), (8, absolute, "item"),
                               (24, absolute, "hook_code"), (32, absolute, "item")])
        values = [(0, absolute, "item")]
        if irelative:
            values.append((2*w, absolute, "private_choose"))
        rows(".data", data, values)
        rows(".tdata", tls, [(0, absolute, "item")])
        rows(".init_array", init, [(0, absolute, "hook")])
        rows(".fini_array", fini, [(0, absolute, "hook")])
    elif not library:
        branch, ie = INPUTS[machine]
        rows(".text", code, [(0, branch, "choose"), (16, ie, "thread")])
        if v1:
            rows(".opd", opd, [(0, absolute, "_start")])
        rows(".preinit_array", pre, [(0, absolute, "pre_hook" if v1 else "_start")])
        rows(".rodata", refs, [(0, absolute, "item")])
    shstr = section(".shstrtab", 3, names + b".shstrtab\0")
    content.extend(bytes(-len(content) % w))
    ident = b"\x7fELF" + bytes([w//4, be+1, 1])
    content[:eh] = pack("16sHHI"+word*3+"IHHHHHH", ident, 1, machine, 1,
                        0, 0, len(content), flags, eh, 0, 0, sh, len(headers)//sh, shstr)
    path.write_bytes(content + headers)


def fixture(root, linker, record):
    name, *values = record.split()
    target = list(map(int, values))
    dest = root / name
    dest.mkdir(exist_ok=True)
    flags = ["--be8"] if name == "ArmBe" else []
    if name in ("Ppc64V1", "Sh4", "Sh4Be"):
        flags = ["--flavor", "ld.bfd"]
    ld = [linker, *flags, "--hash-style=both"]
    write_object(dest / "provider.o", target, True)
    write_object(dest / "exe.o", target, False)
    (dest / "versions").write_text("PARITY { global: item; choose; hook; thread; };\n")
    subprocess.run([*ld, "-shared", "-soname", "provider.so", "--version-script", "versions",
                    "-o", "provider.so", "provider.o"], cwd=dest, check=True)
    subprocess.run([*ld, "-z", "lazy", "-o", "exe", "exe.o", "provider.so"],
                   cwd=dest, check=True)


def run(root, linker):
    probe = root / "probe"
    build_probe(Path(__file__).with_name("dyn_parity_probe.rs"), probe,
                {"bald_elf_arch_dynamic", "bald_elf_types"})
    records = subprocess.check_output([probe], text=True)
    (root / "records").write_text(records)
    for record in records.splitlines():
        fixture(root, linker, record)
    subprocess.run(["lean", "-DwarningAsError=true", "--run",
                    "verification/DynParityReplay.lean", root], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", required=True, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        run(Path(directory), args.linker.resolve())
