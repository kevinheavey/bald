"""Cross-object programs with independently placed and stripped load images."""

from pathlib import Path
import shutil
import struct

from link_arch_audit import stripped
from link_arch_frames import functions, read_frames
from link_arch_tools import execute, reference
from link_reference_tools import named_sections, require, run


def section(data, name=".text"):
    [header] = named_sections(data, name)
    return struct.unpack_from("<Q", data, header + 24)[0]


def worker(clang, target, frame):
    name = target + ("-frame.o" if frame else "-worker.o")
    run(clang, "--target=" + target + "-linux-gnu", "-O2", "-ffreestanding", "-fno-pic",
        "-fasynchronous-unwind-tables" if frame else "-fno-asynchronous-unwind-tables",
        "-x", "c", "-c", "-", "-o", name, source="""
__attribute__((visibility("hidden"))) const volatile int answer = 39;
extern int add(int);
int worker(void) { return add(answer) + 1; }
""")
    return name


def program(args, target, machine, name, inputs, *, frame=False, external=True):
    image, syms = reference(args.ref, name, machine, inputs)
    qemu = shutil.which("qemu-" + target)
    if frame:
        start, size = functions(image)["worker"]
        require(read_frames(image)[start][0] == size, (name, "frame range"))
    for tool, suffix in [(None, ""), (args.bald, ".bald"), (args.lld, ".lld")]:
        path = name + suffix
        if suffix:
            if not tool or not external:
                continue
            run(tool, "-static", "-o", path, *inputs)
            run(args.ref, "--audit", path, *inputs)
        if qemu:
            execute(qemu, path, 42)
        # An unreferenced frame table requires the section directory.
        if not frame:
            Path("bare").write_bytes(stripped(Path(path).read_bytes()))
            run(args.ref, "--audit-stripped", "bare", *inputs)
    return image, syms
