"""Compound assignment, the location counter and symbol replacement."""

from pathlib import Path
import shutil
import struct

from link_reference_tools import assemble, at, execute, require, run, symbols


SOURCE = """
answer = 9;
SECTIONS {
  . = 0x410000;
  .text : { *(.text*) }
  answer *= 1 + 2;
  answer /= 3;
  answer <<= 4;
  answer |= 11;
  answer >>= 1;
  answer &= 127;
  answer ^= 64;
  answer -= 1;
  answer += 30;
  . = 0x420000;
  . += 16;
  .data : {
    *(.data .data.a)
    . += 3 * 4;
    marker = .;
    *(.data.b)
    LONG(answer)
  }
  .bss (NOLOAD) : {
    begin = .;
    *(.bss*)
    . += 0x1000;
    finish = .;
  }
  ASSERT(answer == 42, "compound expression")
}
"""


def check_assignments(ref, linkers):
    obj = assemble("updates", """
        .globl _start
        _start:
            mov $answer,%edi
            add scratch(%rip),%edi
            mov $60,%eax
            syscall
        .section .data.a,"aw"
        .long 17
        .section .data.b,"aw"
        .globl second
        second: .long answer
        .bss
        .globl scratch
        scratch: .zero 4
    """)
    script = Path("updates.ld")
    args = ["-T", script, obj]
    tools = [[ref], *linkers]
    if lld := shutil.which("ld.lld"):
        tools.append([lld, "-e", "_start", "--build-id=none", "-static"])
    script.write_text(SOURCE)
    for i, tool in enumerate(tools):
        out = Path(f"update-{i}")
        run(*tool, "-o", out, *args)
        execute(out, 42)
        names = symbols(out)
        require(names["answer"] == (42, "A"), (tool, names))
        require(names["second"][0] == names["marker"][0] == 0x420020, (tool, names))
        require(names["finish"][0] - names["begin"][0] == 4100, (tool, names))
        data = out.read_bytes()
        require(struct.unpack_from("<I12sII", data, at(data, 0x420010)) == (17, bytes(12), 42, 42),
                (tool, "updated location"))
        if not i:
            run(ref, "--check", out, *args)
        run(ref, "--audit", out, *args)
        stripped = bytearray(data)
        stripped[40:48], stripped[58:64] = bytes(8), bytes(6)
        Path("updates-bare").write_bytes(stripped)
        run(ref, "--audit-stripped", "updates-bare", *args)
    script.write_text(SOURCE.replace(". += 3 * 4", ". += 4 * 4"))
    run(ref, "--audit-stripped", "updates-bare", *args, failure="uncaught exception")
    for src in [
        SOURCE.replace("answer = 9;", ""),
        SOURCE.replace("answer /= 3", "answer /= 0"),
        SOURCE.replace(". += 3 * 4", ". -= 4"),
        SOURCE.replace(". += 16", ". += 0xffffffffffbe0000"),
        SOURCE.replace("answer += 30", "answer += (30"),
    ]:
        script.write_text(src.replace('ASSERT(answer == 42, "compound expression")', ""))
        run(ref, "-o", "invalid-update", *args, failure="uncaught exception")
        require(not Path("invalid-update").exists(), src)
    return len(tools) - 1
