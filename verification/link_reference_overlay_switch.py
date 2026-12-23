"""Exercise ROM-to-RAM copy and relocation with executable overlay code."""
from pathlib import Path
import struct
import subprocess

from link_reference_phdr import without_sections
from link_reference_tools import assemble, require, run


def switch_source():
    # Use the linker's generated boundaries for each transfer and its
    # own direct calls for both entries. Never make the window RWX.
    def call(member, entry, result):
        return f"""
            mov $3,%edx
            call protect
            mov $__load_start_{member},%esi
            mov $__load_stop_{member},%ecx
            sub %esi,%ecx
            rep movsb
            mov $5,%edx
            call protect
            call {entry}
            cmp ${result},%eax
            jne failed
        """

    return """
        .globl _start, afunc, bfunc, value
        _start:
    """ + call("fast", "afunc", 33) + call("slow", "bfunc", 47) + call("fast", "afunc", 33) + """
            mov $42,%edi
            jmp exit
        protect:
            mov $afunc,%edi
            mov $4096,%esi
            mov $10,%eax
            syscall
            test %eax,%eax
            jne failed
            ret
        failed:
            mov $1,%edi
        exit:
            mov $60,%eax
            syscall
        .section .fast,"ax",@progbits
        afunc: mov value(%rip),%eax; ret
        .section .slow,"ax",@progbits
        bfunc: mov value(%rip),%eax; add $14,%eax; ret
        .section .last,"a",@progbits
        value: .long 33
    """


def boot(image, expected, *emulator):
    # Linux cannot map two payloads at one VMA. Present it with an empty
    # RAM page and contiguous read-only ROM at the physical addresses.
    # The entry code, instructions and relocated fields stay unchanged.
    data = bytearray(image.read_bytes())
    phoff, = struct.unpack_from("<Q", data, 32)
    count, = struct.unpack_from("<H", data, 56)
    headers = []
    rom = bytearray()
    for h in range(phoff, phoff+56*count, 56):
        kind, _, off, address, physical, size, memory, _ = struct.unpack_from("<II6Q", data, h)
        if kind == 1 and address == 0x420000:
            require(physical == 0x520000+len(rom) and 0 < size == memory <= 4096, "invalid ROM")
            headers.append(h)
            rom.extend(data[off:off+size])
    ram, storage = headers
    source, = struct.unpack_from("<Q", data, storage+8)
    data.extend(bytes(-len(data) % 4096))
    struct.pack_into("<II6Q", data, ram, 1, 6, 0, 0x420000, 0x420000, 0, 4096, 4096)
    struct.pack_into("<II6Q", data, storage, 1, 4, len(data), 0x520000, 0x520000, len(rom), len(rom), 4096)
    data.extend(rom)
    runner = Path("overlay-runner")
    runner.write_bytes(data)
    runner.chmod(0o700)
    p = subprocess.run([*emulator, runner.absolute()], capture_output=True, timeout=10)
    require((p.returncode, p.stdout, p.stderr) == (expected, b"", b""), (runner, p))
    return source


def check_switch(ref, gnu, table):
    script = Path("switch.ld")
    script.write_text(table.replace("0x430000", "0x530000"))
    obj = assemble("switch", switch_source())
    args = ["--gc-sections", "-T", script, obj]
    for i, tool in enumerate([[ref], gnu[0]]):
        image = Path(f"switch-{i}")
        run(*tool, "-o", image, *args)
        run(ref, "--audit", image, *args)
        bare = without_sections(image.read_bytes())
        run(ref, "--audit-stripped", bare, *args)
        start = boot(bare, 42)
        # Change only the ADD immediate in the second function. Its
        # run address still equals the first function's run address.
        bad = bytearray(bare.read_bytes())
        require(bad[start+6:start+10] == bytes.fromhex("83c00ec3"), "missing second member")
        bad[start+8] ^= 1
        bare.write_bytes(bad)
        run(ref, "--audit-stripped", bare, *args, failure="invalid overlay payload")
        boot(bare, 1)
    return 1, 2
