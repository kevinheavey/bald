"""Cross-object programs with independently placed and stripped load images."""

from pathlib import Path
import shutil
import struct
import subprocess

from link_arch_audit import stripped
from link_arch_frames import functions, read_frames, rust_compiler
from link_arch_tools import execute, reference
from link_reference_tools import named_sections, require, run


def section(data, name=".text"):
    [header] = named_sections(data, name)
    return struct.unpack_from("<Q", data, header + 24)[0]


def worker_source(*, hidden):
    visibility = '__attribute__((visibility("hidden"))) ' if hidden else ''
    return visibility + """const volatile int answer = 39;
extern int add(int);
int worker(void) { return add(answer) + 1; }
"""


def worker(clang, target, frame, *, pic=False, cpu=None, model=None):
    stem = target + ("-pic" if pic else "") + (cpu or "") + (model or "")
    name = stem + ("-frame.o" if frame else "-worker.o")
    processor = ["-mcpu=" + cpu] if cpu else []
    if model:
        processor.append("-mcmodel=" + model)
    run(clang, "--target=" + target + "-linux-gnu", "-O2", "-ffreestanding", *processor,
        "-fPIC" if pic else "-fno-pic",
        "-fasynchronous-unwind-tables" if frame else "-fno-asynchronous-unwind-tables",
        "-x", "c", "-c", "-", "-o", name, source=worker_source(hidden=not pic))
    return name


RUST_WORKER = """
#![no_std]
extern "C" { fn add(x: i32) -> i32; }

#[no_mangle]
pub static answer: i32 = 39;

#[no_mangle]
pub unsafe extern "C" fn worker() -> i32 {
    add(core::ptr::read_volatile(&answer)) + 1
}
"""


def rust_worker(target, start, check):
    triple = target + "-unknown-linux-gnu"
    rustc = rust_compiler(triple)
    if not rustc:
        print("Skipping Rust worker without", triple)
        return
    path = target + "-rust.o"
    run(rustc, "--target", triple, "--edition=2021", "--crate-type=lib", "--emit=obj",
        "-Copt-level=2", "-Cpanic=abort", "-Cforce-unwind-tables=yes", "-Crelocation-model=pic",
        "-o", path, "-", source=RUST_WORKER)
    check("rust-frame", ["--gc-sections", start, path], frame=True,
          gnu=shutil.which(target + "-linux-gnu-ld"))
    print(target, "no_std Rust frame, PIC load and external call passed")


def program(args, target, machine, name, inputs, *, frame=False, external=True, cpu=None, gnu=None,
            expected=42):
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
            execute(qemu, path, expected, cpu=cpu)
        # An unreferenced frame table requires the section directory.
        if not frame:
            Path("bare").write_bytes(stripped(Path(path).read_bytes()))
            run(args.ref, "--audit-stripped", "bare", *inputs)
    return image, syms
