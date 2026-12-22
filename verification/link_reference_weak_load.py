"""BFD can turn unresolved weak loads into LEA or a zero immediate."""

from pathlib import Path
import struct

from link_reference_sections import stripped
from link_reference_static import images
from link_reference_tools import at, require, run, symbols


def load(ref, producers, name):
    for hints in ("yes", "no"):
        obj = f"load-{name}-{hints}.o"
        run("as", "--64", "-mrelax-relocations="+hints, "-o", obj, source=f"""
            .weak {name}
            {".hidden _DYNAMIC" if name == "_DYNAMIC" else ""}
            .globl _start
            _start:
                mov {name}@GOTPCREL(%rip),%rax
                mov {name}@GOTPCREL(%rip),%rdx
                mov {name}@GOTPCREL(%rip),%r8
                mov {name}@GOTPCREL(%rip),%r15
                or %rdx,%rax
                or %r8,%rax
                or %r15,%rax
                xor %edi,%edi
                test %rax,%rax
                setz %dil
                add $41,%edi
                mov $60,%eax
                syscall
            .section .note.GNU-stack,"",@progbits
        """)
        args = ["--no-relax", obj]
        copies = images(ref, producers, f"weak-load-{name}-{hints}", args, 42)
        for _, path in copies:
            stripped(ref, path, args)
            run(ref, "--audit", path, obj)
        # Exercise both rewrites even when the installed BFD leaves a
        # load indirect. Preserve the unreferenced slot and the layout.
        original = copies[0][1]
        data = bytearray(original.read_bytes())
        base = symbols(original)["_start"][0]
        off = at(data, base)
        for i, reg in enumerate((0, 2, 8, 15)):
            pos = off + 7*i
            require(data[pos+1] == 0x8b, "expected indirect movq")
            if hints == "yes":
                data[pos:pos+7] = bytes([0x48 + reg//8, 0xc7, 0xc0 + reg%8, 0, 0, 0, 0])
            else:
                data[pos+1] = 0x8d
                struct.pack_into("<i", data, pos+3, -(base+7*(i+1)))
        Path("direct-load").write_bytes(data)
        run(ref, "--audit", "direct-load", *args)
        stripped(ref, "direct-load", args)
        run(ref, "--check", "direct-load", *args, failure="image does not satisfy")
        for field in (0, 1, 2, 3, 6):
            bad = data.copy()
            bad[off+21+field] ^= 1
            Path("wrong-load").write_bytes(bad)
            run(ref, "--audit", "wrong-load", *args, failure="GOT references")
            stripped(ref, "wrong-load", args, failure="GOT references")

        # An explicit assignment is a real provider, even at address zero.
        provided = [*args, f"--defsym={name}=0"]
        path = Path(f"provided-{name}-{hints}")
        run(ref, "-o", path, *provided)
        changed = bytearray(path.read_bytes())
        pos = at(changed, symbols(path)["_start"][0])
        changed[pos:pos+28] = data[off:off+28]
        Path("wrong-provider").write_bytes(changed)
        run(ref, "--audit", "wrong-provider", *provided, failure="GOT references")
        stripped(ref, "wrong-provider", provided, failure="GOT references")


def check_weak_load(ref, producers):
    load(ref, producers, "_DYNAMIC")
    load(ref, producers, "optional_callback")
    print("Weak loads, low and high registers, explicit zero definitions and corruptions passed")
