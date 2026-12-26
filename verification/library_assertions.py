"""Check library ASSERTs against real GNU ld and Bald links, including stale outputs."""

from contextlib import chdir
from pathlib import Path
import subprocess
import sys
import tempfile

from link_reference_tools import require, run


def check(compare, meaning, bald):
    args = ["-L.", "-lcheck"]
    linkers = {"gnu": ["ld.bfd"], "bald": [bald, "--flavor", "ld.bfd"]}
    run("as", "-o", "entry.o", source="""
.globl _start
_start: mov $60,%eax
        xor %edi,%edi
        syscall
.section .note.GNU-stack,"",@progbits
""")

    def script(expr, include):
        # BFD's file format probe can reject punctuation such as '*' before the
        # script parser sees it. The included file goes straight to the parser.
        assertion = f'ASSERT ({expr}, "bad constant")'
        Path("libcheck.so").write_text('INPUT(entry.o) ASSERT(1, "first")\n' +
                                       ("INCLUDE more.ld" if include else assertion) + "\n")
        if include:
            Path("more.ld").write_text(assertion + "\n")

    def validate(path, status, message=""):
        for cmd in ([compare, path, *args], [meaning, path, "--", *args]):
            p = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
            require(p.returncode == status and message in p.stderr, (cmd, status, message, p))

    for include, yes, no in [
        (False, "1+2==3", "1+2==4"),
        (False, "0x10 == 16", "0x10 == 10"),
        (False, "9 - 3 - 2 == 4", "9 - 3 - 2 == 8"),
        (False, "9 / 3", "2 / 3"),
        (True, "2 + 3 * 4 == 14", "(2 + 3) * 4 == 14"),
        (True, "5 % 3 != 1 && 4 >= 4", "5 % 3 != 2 && 4 >= 4"),
        (True, "1 < 2 || 3 > 4", "1 > 2 || 4 <= 3"),
    ]:
        script(yes, include)
        for name, linker in linkers.items():
            run(*linker, *args, "-o", name)
            run("./" + name)
            validate(name, 0)
        script(no, include)
        for name, linker in linkers.items():
            run(*linker, *args, "-o", "failed", failure="bad constant")
            validate(name, 2, "bad constant")

    # Real successful links are still outside the evaluator if the condition
    # needs a symbol, a section or an operation it does not know.
    for expr in ["_start != 0", "SIZEOF(.text) > 0", "DEFINED(_start)", "1 << 2"]:
        script(expr, True)
        for name, linker in linkers.items():
            run(*linker, *args, "-o", name)
            validate(name, 2, "unsupported")
    for expr in ["missing", "1 || missing", "0 && missing",
                 "1 / 0", "1 % 0", "08", "1 - 2", "9223372036854775807 + 1", "0x8000000000000000",
                 "1 +", "1 2", "1) + (2", "1 ? 2 : 3", "1" * 513]:
        script(expr, True)
        validate("gnu", 2, "unsupported")
    script("1 + unknown", False)
    validate("bald", 2, "unsupported")

    # Do not discard tokens following the expression or skip a later failure.
    for tail, error in [('ASSERT(1 + 1, "ok") ASSERT(0, "later")', "later"),
                        ('ASSERT(1 + 1, "ok") UNKNOWN(x)', "unsupported"),
                        ('ASSERT(1 + 1, "ok", "extra")', "unsupported")]:
        Path("libcheck.so").write_text("INPUT(entry.o) " + tail)
        validate("gnu", 2, error)

    # A true condition still requires the output to implement entry.o.
    script("2 + 2 == 4", False)
    for name in linkers:
        data = Path(name).read_bytes()
        code = bytes.fromhex("b8 3c 00 00 00 31 ff 0f 05")
        require(data.count(code) == 1, name)
        Path("damaged").write_bytes(data.replace(code, code[:-1] + b"\x06"))
        validate("damaged", 1)
    print("Library ASSERTs passed for GNU ld and Bald, including false, unsupported and damaged controls")


if __name__ == "__main__":
    tools = [Path(arg).resolve() for arg in sys.argv[1:]]
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        check(*tools)
