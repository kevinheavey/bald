"""Cross-object programs with independently placed and stripped load images."""

from pathlib import Path
import shutil
import struct
import subprocess

from link_arch_audit import stripped
from link_arch_frames import functions, read_frames
from link_arch_tools import execute, reference
from link_reference_tools import named_sections, require, run


def section(data, name=".text"):
    [header] = named_sections(data, name)
    return struct.unpack_from("<Q", data, header + 24)[0]


def worker(clang, target, frame, *, pic=False, cpu=None, model=None):
    stem = target + ("-pic" if pic else "") + (cpu or "") + (model or "")
    name = stem + ("-frame.o" if frame else "-worker.o")
    processor = ["-mcpu=" + cpu] if cpu else []
    if model:
        processor.append("-mcmodel=" + model)
    run(clang, "--target=" + target + "-linux-gnu", "-O2", "-ffreestanding", *processor,
        "-fPIC" if pic else "-fno-pic",
        "-fasynchronous-unwind-tables" if frame else "-fno-asynchronous-unwind-tables",
        "-x", "c", "-c", "-", "-o", name, source="""
#ifndef __PIC__
__attribute__((visibility("hidden")))
#endif
const volatile int answer = 39;
extern int add(int);
int worker(void) { return add(answer) + 1; }
""")
    return name


def program(args, target, machine, name, inputs, *, frame=False, external=True, cpu=None, gnu=None):
    image, syms = reference(args.ref, name, machine, inputs)
    qemu = shutil.which("qemu-" + target)
    if qemu and cpu:
        # QEMU user-mode can return status 1 after printing the CPU list.
        probe = subprocess.run([qemu, "-cpu", "help"], text=True, capture_output=True, timeout=10)
        if cpu not in probe.stdout + probe.stderr:
            print(f"Skipping {cpu} execution with this QEMU")
            qemu = None
    if frame:
        start, size = functions(image)["worker"]
        require(read_frames(image)[start][0] == size, (name, "frame range"))
    for tool, suffix in [(None, ""), (args.bald, ".bald"), (args.lld, ".lld"), (gnu, ".gnu")]:
        path = name + suffix
        if suffix:
            if not tool or not external:
                continue
            separate = ["-z", "separate-code"] if suffix == ".gnu" else []
            run(tool, "-static", *separate, "-o", path, *inputs)
            run(args.ref, "--audit", path, *inputs)
        if qemu:
            execute(qemu, path, 42, cpu=cpu)
        # An unreferenced frame table requires the section directory.
        if not frame:
            Path("bare").write_bytes(stripped(Path(path).read_bytes()))
            run(args.ref, "--audit-stripped", "bare", *inputs)
    return image, syms
