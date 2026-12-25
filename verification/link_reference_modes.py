"""Names that only one of GNU ld and LLD defines, in the mode of each linker."""

import shutil
import struct
import subprocess
from pathlib import Path

from link_reference_tools import assemble, require, run

NAMES = """__dso_handle __ehdr_start __executable_start etext _etext __etext edata _edata __bss_start end _end __rela_iplt_start
__rela_iplt_end __preinit_array_start __preinit_array_end __init_array_start __init_array_end __fini_array_start __fini_array_end
__start_foo __stop_foo __start_bar __stop_bar _DYNAMIC __tdata_start __GNU_EH_FRAME_HDR""".split()
# Uses that the reference refuses although the linker of the mode has an answer.
REFUSED = {("ld.bfd", "__tdata_start"), ("ld.bfd", "__GNU_EH_FRAME_HDR"), ("ld.lld", "__bss_start")}


def answer(*args):
    """What the word at `probe` holds: zero, an address, or nothing if the link is refused."""
    path = Path("mode-image")
    path.unlink(missing_ok=True)
    p = subprocess.run(args, capture_output=True, text=True, timeout=60)
    if p.returncode:
        return None
    data = path.read_bytes()
    return struct.unpack_from("<Q", data, data.index(b"MARKMARK")+8)[0] != 0


def check_modes(ref):
    for strong in (False, True):
        for name in NAMES:
            use = assemble("mode-use", f"""
                .globl _start
                _start: mov $probe,%eax
                        mov $kept,%eax
                        ret
                .data
                probe: .ascii "MARKMARK"
                {"" if strong else ".weak " + name}
                .quad {name}
                .section foo,"aw"
                kept: .quad 7
            """)
            for tool in ("ld.bfd", "ld.lld"):
                if not shutil.which(tool):
                    continue
                for flags in ([], ["--gc-sections"]):
                    case = (tool, name, strong, flags)
                    wanted = answer(tool, "-static", *flags, use, "-o", "mode-image")
                    found = answer(ref, "-o", "mode-image", f"--flavor={tool}", *flags, use)
                    refused = (tool, name) in REFUSED and (tool == "ld.bfd" or flags)
                    require(found is None if refused else found == wanted, (case, wanted, found))
    # GNU ld's own output passes the audit.
    weak = assemble("mode-weak", """
        .weak __dso_handle
        .globl _start
        _start: lea __dso_handle(%rip),%rdi
                add $42,%edi
                mov $60,%eax
                syscall
    """)
    run("ld.bfd", "-static", "--build-id=none", "-o", "mode-gnu", weak)
    run(ref, "--audit", "mode-gnu", "--flavor=ld.bfd", weak)
