"""Construct target-endian mixed input tables, including GOT requests."""
import argparse
from pathlib import Path
import struct
import tempfile
import subprocess

from link_probe import HERE, build_probe

GOT = {62: 27, 3: 3, 183: 315, 40: 26, 243: 41, 42: 160, 22: 24, 258: 75,
       21: 15, 20: 15, 43: 13, 4: 10}


def object_file(machine, w, big, flags, rel, _, absolute, _glob, _jmp, mix):
    small = w == 4
    endian = ">" if big else "<"
    word = "I" if small else "Q"
    names = b"\0inside\0alpha\0beta\0anchor\0hidden\0"
    shnames = b"\0.symtab\0.data\0.strtab\0.rela.data\0.rel.data\0.shstrtab\0"

    def pack(fmt, *args):
        return struct.pack(endian + fmt, *args)

    def sym(name, info, idx, off, visibility=0):
        start = names.index(name)
        if small:
            return pack("IIIBBH", start, off, 0, info, visibility, idx)
        return pack("IBBHQQ", start, info, visibility, idx, off, 0)

    syms = bytes(8+2*w) + sym(b"inside", 1, 2, w) + sym(b"alpha", 17, 0, 0)
    syms += sym(b"beta", 17, 0, 0) + sym(b"anchor", 17, 2, 0) + sym(b"hidden", 17, 2, w*2, 2)
    entries = [(absolute, i, v) for i, v in [(1, 17), (2, 8), (3, -9), (5, -2), (4, 6), (2, 0)]]
    if mix:
        entries.extend((GOT[machine], i, 0) for i in [2, 3, 1, 2, 3, 1])
    data = bytearray()
    rows = bytearray()
    for kind, symbol, addend in entries:
        bits = addend % (1 << (8*w))
        inplace = rel or machine == 42
        rows += pack(word*2, len(data), (symbol << (8 if small else 32)) | kind)
        if not rel:
            rows += pack(word, 0 if inplace else bits)
        data += pack(word, bits if inplace else 0)
    eh, sh = (52, 40) if small else (64, 64)
    content = bytearray(eh)
    headers = bytearray(sh)

    def section(name, kind, payload, link=0, info=0, stride=0, attrs=0):
        content.extend(bytes(-len(content) % w))
        headers.extend(pack("II"+word*4+"II"+word*2, shnames.index(name), kind, attrs,
                            0, len(content), len(payload), link, info, w, stride))
        content.extend(payload)

    section(b".symtab", 2, syms, 3, 2, len(syms)//6)
    section(b".data", 1, data, attrs=3)
    section(b".strtab", 3, names)
    section(b".rel.data" if rel else b".rela.data", 9 if rel else 4, rows, 1, 2, len(rows)//len(entries), 0x40)
    section(b".shstrtab", 3, shnames)
    content.extend(bytes(-len(content) % w))
    ident = b"\x7fELF" + bytes([w//4, big+1, 1])
    content[:eh] = pack("16sHHI"+word*3+"IHHHHHH", ident, 1, machine, 1,
                        0, 0, len(content), flags, eh, 0, 0, sh, 6, 5)
    return content + headers


def build(linker, tmp):
    classes = tmp / "classes"
    build_probe(HERE / "dyn_scan_probe.rs", classes, {"bald_reloc_scan_x86_64_classes"})
    (tmp / "rclass").write_bytes(subprocess.check_output([classes]))
    abi = tmp / "abi"
    build_probe(HERE / "dyn_abi_probe.rs", abi, {"bald_elf_arch_dynamic", "bald_elf_types"})
    for line in subprocess.check_output([abi], text=True).splitlines():
        name, *values = line.split()
        for mix in (0, 1):
            obj = tmp / f"{name}-{mix}.o"
            obj.write_bytes(object_file(*map(int, values), mix))
            for mode in ("gnu", "lld", "nocomb"):
                cmd = [linker, "--flavor", "ld.bfd" if mode == "gnu" else "ld.lld",
                       "-shared", "-soname", "scan.so", "--hash-style=both",
                       "--section-start=.data=0x200000", "--section-start=.got=0x400000"]
                if name == "X86" and mode == "gnu":
                    cmd += ["-m", "elf_i386"]
                if name == "ArmBe":
                    cmd += ["--be8"]
                if mode == "nocomb":
                    cmd += ["-z", "nocombreloc"]
                out = tmp / f"{name}-{mix}-{mode}.so"
                result = subprocess.run([*cmd, "-o", out, obj], stderr=subprocess.PIPE, text=True)
                if name == "Ppc64V1" and mode != "gnu":
                    if not result.returncode or "ELFv1 ABI is incompatible" not in result.stderr:
                        raise RuntimeError("missing ELFv1 LLD rejection")
                elif result.returncode:
                    raise RuntimeError(result.stderr)
    synthetic(linker, tmp)


def synthetic(linker, tmp):
    for name, source in [
        ("provider", """
.data
.globl owner, alias
.type owner,@object
.type alias,@object
.size owner,8
.size alias,8
owner:
alias:
.quad 100
"""),
        ("copy", """
.text
.globl _start
_start:
 mov owner(%rip),%rax
 mov alias(%rip),%rcx
"""),
        ("ifunc", """
.text
.type local,@gnu_indirect_function
local:
 ret
.type second,@gnu_indirect_function
second:
 ret
.globl call
call:
 call local
 call second
 ret
"""),
    ]:
        subprocess.run(["as", "--64", "-o", tmp / (name + ".o")], input=source, text=True, check=True)
    subprocess.run([linker, "--flavor", "ld.bfd", "-shared", "--hash-style=both",
                    "-soname", "provider.so", "-o", tmp / "provider.so", tmp / "provider.o"], check=True)
    for mode in ("ld.bfd", "ld.lld"):
        cmd = [linker, "--flavor", mode, "--hash-style=both"]
        subprocess.run([*cmd, "-pie", "-soname", "copy.out", "-dynamic-linker", "/lib64/ld-linux-x86-64.so.2",
                        "--section-start=.bss=0x600000", "-o", tmp / f"copy-{mode}",
                        tmp / "copy.o", tmp / "provider.so"], check=True)
        subprocess.run([*cmd, "-shared", "-soname", "ifunc.so", "--section-start=.text=0x200000",
                        "--section-start=.got.plt=0x400000", "--section-start=.igot.plt=0x600000",
                        "-o", tmp / f"ifunc-{mode}", tmp / "ifunc.o"], check=True)


def deferred(linker, tmp):
    # The general-dynamic call at .text+0xc disappears in a static link.
    # Keep that same relocation offset in another file or section.
    call = " call __tls_get_addr@PLT\n"
    gd = (".text\n.globl _start\n_start:\n data16 leaq x@tlsgd(%rip), %rdi\n"
          " .byte 0x66,0x66,0x48\n" + call)
    tls = '.section .tdata,"awT",@progbits\n.globl x\nx: .long 1\n'
    live = " .fill 11,1,0x90\n" + call + " ret\n"
    for name, source in [
        ("relaxed", gd + " ret\n" + tls),
        ("mixed", gd + call + " ret\n" + tls),
        ("section", gd + ' ret\n.section .text.live,"ax",@progbits\n' + live + tls),
        ("direct", ".text\n" + live),
        ("many", gd + call * 5 + " ret\n" + tls),
    ]:
        subprocess.run(["as", "--64", "-o", tmp / (name + ".o")], input=source, text=True, check=True)
    direct = ["direct.o:(.text+0xc)"]
    for inputs, sites in [
        (["relaxed"], []),
        (["mixed"], ["mixed.o:(.text+0x11)"]),
        (["section"], ["section.o:(.text.live+0xc)"]),
        (["relaxed", "direct"], direct),
        (["direct", "relaxed"], direct),
        (["many"], [f"many.o:(.text+0x{i:x})" for i in range(17, 42, 5)]),
    ]:
        args = [linker, "--flavor", "ld.lld", "-static", "--warn-unresolved-symbols",
                "-o", tmp / "deferred", *(tmp / (name + ".o") for name in inputs)]
        result = subprocess.run(args, check=True, stderr=subprocess.PIPE, text=True)
        expected = ["bald: warning: undefined symbol: __tls_get_addr"] if sites else []
        expected.extend(f">>> referenced by {tmp}/{site}" for site in sites[:3])
        if len(sites) > 3:
            expected.append(f">>> referenced {len(sites)-3} more times")
        if result.stderr.splitlines() != expected:
            raise ValueError(f"deferred TLS {inputs}: expected {expected}, saw {result.stderr}")
    print("Verified deferred TLS site identity, diagnostic order and truncation in six links")


def replay(linker, tmp):
    build(linker, tmp)
    subprocess.run(["lean", "-DwarningAsError=true", "--run", HERE / "DynScanReplay.lean", tmp], check=True)
    deferred(linker, tmp)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    linker = parser.parse_args().linker.resolve()
    with tempfile.TemporaryDirectory() as work:
        tmp = Path(work)
        replay(linker, tmp)
