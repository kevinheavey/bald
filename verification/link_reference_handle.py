"""Freestanding C++ destructor registration with and without a startup object."""

from pathlib import Path
import shutil
import struct

from link_reference_boundaries import from_loads
from link_reference_sections import stripped
from link_reference_static import images, symbol_position
from link_reference_tools import assemble, at, execute, require, run

SOURCE = r"""
static void (*cleanup)(void *);
static void *target;
static void *cookie;
static volatile int status;
extern "C" int __cxa_atexit(void (*call)(void *), void *obj, void *handle) {
    cleanup = call;
    target = obj;
    cookie = handle;
    return 0;
}
struct Guard {
    Guard() { status = 19; }
    ~Guard() { status = status + 23; }
};
static Guard guard;
extern "C" void (*__init_array_start[])();
extern "C" void (*__init_array_end[])();
extern "C" void _start() {
    for (auto p = __init_array_start; p < __init_array_end; p++) (*p)();
    if (cookie && cleanup && target == &guard) cleanup(target);
    __asm__ volatile("syscall" :: "a"(60), "D"(status) : "rcx", "r11", "memory");
    __builtin_unreachable();
}
"""


def check_handle(ref, producers):
    provider = assemble("handle-provider", """
        .data
        .globl __dso_handle
        .hidden __dso_handle
        .type __dso_handle,@object
        .size __dso_handle, 8
        __dso_handle: .quad 0
    """)
    run("ar", "rcs", "startup.a", provider)
    weak = assemble("weak-handle", """
        .weak __dso_handle
        .globl _start
        _start:
            lea __dso_handle(%rip), %rcx
            xor %edi, %edi
            test %rcx, %rcx
            je done
            mov $42, %edi
        done:
            mov $60, %eax
            syscall
    """)
    # A weak demand alone leaves the real object in the library.
    fallback = [p for p in producers if p != "ld.bfd"]
    inputs = ["--gc-sections", weak, "startup.a"]
    for tool, path in images(ref, fallback, "weak-handle", inputs, 42):
        stripped(ref, path, inputs)
        data = path.read_bytes()
        pos = symbol_position(data, "__dso_handle")
        value, size = struct.unpack_from("<QQ", data, pos+8)
        require((value, size) == (from_loads(data)["__ehdr_start"], 0), path)
        if tool == ref:
            # The initial LEA is seven bytes including its displacement.
            stale = bytearray(data)
            entry, = struct.unpack_from("<Q", data, 24)
            stale[at(data, entry)+3] ^= 8
            Path("wrong-cookie").write_bytes(stale)
            run(ref, "--audit", "wrong-cookie", *inputs, failure="observed bytes")
            stripped(ref, "wrong-cookie", inputs, failure="observed bytes")
            run(ref, "--check", "wrong-cookie", *inputs, failure="image does not satisfy")

    for compiler in ("g++", "clang++"):
        if compiler == "clang++" and not shutil.which(compiler):
            continue
        obj = compiler+"-handle.o"
        run(compiler, "-x", "c++", "-O2", "-c", "-ffreestanding", "-fno-pic", "-fno-pie",
            "-fno-exceptions", "-fno-rtti", "-fno-asynchronous-unwind-tables",
            "-fno-unwind-tables", "-fno-stack-protector", "-o", obj, "-", source=SOURCE)
        for tag, extra in [("fallback", []), ("regular", [provider]), ("archive", ["startup.a"])]:
            case = compiler+"-"+tag
            inputs = ["--gc-sections", obj, *extra]
            # GNU ld requires a startup file. LLD provides the image
            # address when no file defines the handle.
            tools = producers if extra else fallback
            outputs = images(ref, tools, case, inputs, 42)
            if shutil.which("ld.lld"):
                path = Path("lld-"+case)
                run("ld.lld", "-static", "--build-id=none", "-o", path, *inputs)
                execute(path, 42)
                run(ref, "--audit", path, *inputs)
                outputs.append(("ld.lld", path))
            for tool, path in outputs:
                stripped(ref, path, inputs)
                data = path.read_bytes()
                pos = symbol_position(data, "__dso_handle")
                info, visibility, section, value, size = struct.unpack_from("<BBHQQ", data, pos+4)
                require(visibility == 2, (path, visibility))
                if extra:
                    require(info % 16 == 1 and size == 8 and 0 < section < 0xff00, path)
                    require(struct.unpack_from("<Q", data, at(data, value))[0] == 0, path)
                    continue
                require(value == from_loads(data)["__ehdr_start"] and size == 0, path)
                if tool == ref:
                    # A hidden definition is local in the final symbol table.
                    require(info == 0 and section == 0xfff1, path)
                    # Without its visibility, the symbol is no longer recognized.
                    for field, reason in [(5, "missing or ambiguous"), (8, "stale")]:
                        wrong = bytearray(data)
                        wrong[pos+field] ^= 2
                        Path("bad-handle").write_bytes(wrong)
                        run(ref, "--audit", "bad-handle", *inputs, failure=f"{reason} linker-defined symbol")
    print("Static C++ registration, hidden __dso_handle and startup file precedence passed")
