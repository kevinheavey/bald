"""Check imported TLS during C++ exceptions and Rust panics on independent threads."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import tempfile

from link_dynamic import damaged, sections
from link_dynamic_needed import needed
from link_dynamic_tls_compare import evidence
from link_dynamic_objects import link
from link_dynamic_tls_indirect import build
from link_libc import ARGS, INTERP
from link_libc_interop import CPP, NAMES, RUST, execute, inspect
from link_libc_rtti import sym
from link_libc_throw import execute as statuses
from link_libc_vmi import TYPES, THROW, descriptor, inspect as descriptors
from link_reference_tools import assemble, rela_entries, require, run, symbol_name


VARIABLES = """
__thread long cpp_ticks = 5;
__thread long rust_ticks;
__thread volatile int drops = 32;
long *owner(void) { return &cpp_ticks; }
"""
ACCESS = """
extern __thread long cpp_ticks, rust_ticks;
long *MODEL_cpp(void) { return &cpp_ticks; }
long *MODEL_rust(void) { return &rust_ticks; }
"""
CATCH = """
extern "C" void abort() noexcept;
extern "C" volatile int *view() noexcept;
struct Verify {
    ~Verify() { if (drops != 35) abort(); }
};
int main(int argc, char**) {
    thread_local Verify cleanup;
    try { int n = probe(argc); return drops + n; }
    catch (const Detail &d) {
        if (view() != &drops) return 2;
        return *view() + d.code;
    }
    catch (...) { return 1; }
}
"""


def corrupt(ref, out, args):
    data = out.read_bytes()
    sec = sections(data)
    rows = {(symbol_name(data, sec, idx, True), kind): p
            for p, _, kind, idx, _ in rela_entries(data, sec, ".rela.dyn")}
    for name in (b"cpp_ticks", b"rust_ticks"):
        require(all((name, k) in rows for k in (16, 17, 18, 36)), ("missing TLS access", name))
    require(needed(out).count("state.so") == 1 and needed(out).count(Path(INTERP).name) == 1,
            "expected exactly one provider and resolver")
    for dst in [sec[".eh_frame"][0], sec[".gcc_except_table"][0],
                *(struct.unpack_from("<Q", data, rows[n, 1])[0]-8 for n in NAMES)]:
        # Even a write ending with its second word at a personality
        # pointer must conflict with the existing loader request.
        bad = bytearray(data)
        struct.pack_into("<Q", bad, rows[b"cpp_ticks", 36], dst)
        Path("changed").write_bytes(bad)
        run(ref, "--check", "changed", *args, failure="uncaught exception")


def compare_types(ref, out, args):
    run(ref, "--compare-unwind", out, *args)
    data = out.read_bytes()
    syms, rows = evidence(data)
    if (b"_ZTIi", 5) in rows:
        # Leave the RTTI name and address intact but truncate the copy.
        bad = bytearray(data)
        struct.pack_into("<Q", bad, syms[b"_ZTIi"][1]+16, 8)
        Path("short-type").write_bytes(bad)
        run(ref, "--compare-tls", "short-type", *args, failure="uncaught exception")


def mixed(ref, clang, drivers):
    rustc = Path(run("rustc", "--print", "sysroot").strip()) / "bin" / "rustc"
    libdir = Path(run("rustc", "--print", "target-libdir").strip())
    [std] = libdir.glob("libstd-*.so")
    run(rustc, "--edition=2024", "--crate-type=lib", "-Copt-level=2", "-Cprefer-dynamic",
        "-Cpanic=unwind", "-Crelocation-model=pie", "--emit=obj", "--cfg", "shared_tls",
        RUST, "-o", "rust.o")
    build("gcc", "general.o", ["-fno-plt"],
          ACCESS.replace("MODEL", "gd")+"void tick_rust(void) { ++rust_ticks; }")
    build("gcc", "desc.o", ["-mtls-dialect=gnu2"], ACCESS.replace("MODEL", "desc"))
    search = "$ORIGIN:"+str(libdir)
    for cc in ["g++", clang]:
        run(cc, "-std=c++17", "-O2", "-fPIE", "-DSHARED_TLS", "-c", "-x", "c++", "-", "-o", "cpp.o",
            source=CPP.read_text())
        for i, flags in enumerate([["-z", "lazy"], ["-z", "now", "-z", "pack-relative-relocs"]]):
            order = -1 if i else 1
            files = ["rust.o", "cpp.o", "general.o", "desc.o"][::order]
            args = [*flags, "-z", "relro", "-rpath", search, *ARGS, "--rust-std", std,
                    *files, "--as-needed", "state.so"]
            out = Path(f"mixed-{Path(cc).name}-{i}")
            link(ref, out, args)
            execute(out)
            inspect(ref, out, args, NAMES[::order])
            corrupt(ref, out, args)
            if not i:
                run(ref, "--compare-tls", out, *args)
            for driver in drivers:
                run("g++", driver, "-pie", "-pthread", "-Wl,-rpath,"+search, "-o", "other",
                    *files, "state.so", std, "-lgcc_s")
                execute(Path("other"))
                if not i:
                    compare_types(ref, Path("other"), args)


def conditional(ref, drivers):
    # A conditional tail call like Clang 18's "jne abort@PLT" in ~Verify.
    # Force the taken and fallthrough paths on every compiler version.
    body = """
.text
.globl main
.type main,@function
main:
    SETUP
    cmpl $41,%edi
    jne exit@PLT
    movl $17,%eax
    ret
.size main,.-main
"""
    shared = "movq drops@gottpoff(%rip),%rcx\n    addl %fs:(%rcx),%edi\n    addl $8,%edi"
    for setup, deps in [("addl $40,%edi", []), (shared, ["state.so"])]:
        obj = assemble("tail", body.replace("SETUP", setup))
        out = Path("tail-tls" if deps else "tail")
        opts = ["-rpath", "$ORIGIN", *ARGS, obj, *deps]
        link(ref, out, opts)
        statuses(out, [17, 42])
        for driver in drivers:
            run("gcc", driver, "-pie", "-Wl,-rpath,$ORIGIN", "-o", "other", obj, *deps)
            statuses(Path("other"), [17, 42])
        image = out.read_bytes()
        base, size = sections(image)[".text"]
        jcc = image[base:base+size].index(b"\x0f\x85")
        for byte in (jcc, jcc+1, jcc+2):
            damaged(ref, out, opts, ".text", byte, "uncaught exception")
    src = Path(obj).read_bytes()
    sec = sections(src)
    [(p, field)] = [(p, off) for p, off, k, _, _ in rela_entries(src, sec, ".rela.text") if k == 4]
    prefix = sec[".text"][0]+field-2
    for offset, value in [(prefix, 0x10), (prefix+1, 0x75), (p, 1), (p+8, 2), (p+16, 0)]:
        bad = bytearray(src)
        bad[offset] = value
        Path(obj).write_bytes(bad)
        run(ref, "-o", "bad", *opts, failure="expected PLT32 call or jump")
    # Only the first opcode byte overlaps the PC32 field.
    overlap = ".reloc .-3,R_X86_64_PC32,main-4\n    jne"
    assemble("tail", body.replace("SETUP", shared).replace("jne", overlap))
    run(ref, "-o", "bad", *opts, failure="overlapping dynamic instructions")


def class_collisions(ref, out, opts):
    data = out.read_bytes()
    sec = sections(data)
    [desc] = [p for p, _, k, i, _ in rela_entries(data, sec, ".rela.dyn")
              if k == 36 and symbol_name(data, sec, i, True) == b"drops"]
    _, base, _ = sym(data, sec, descriptor("Message").encode(), True)
    start, length = sec[".data.rel.ro"]
    # Cover a VMI header, a base pointer, the public offset and the
    # private handle with the first or second word of the descriptor.
    for dst in [base+16, base+40, start+length-16]:
        bad = bytearray(data)
        struct.pack_into("<Q", bad, desc, dst)
        Path("changed").write_bytes(bad)
        run(ref, "--check", "changed", *opts, failure="uncaught exception")


def classes(ref, clang, drivers):
    # The handler and the cleanup access drops in the provider.
    # A dynamically registered local destructor checks it again at exit.
    for obj, cc, src in [("from.o", "g++", THROW), ("to.o", clang, CATCH)]:
        run(cc, "-std=c++17", "-O2", "-fPIE", "-ffunction-sections", "-fdata-sections",
            "-x", "c++", "-c", "-", "-o", obj, source=TYPES+src)
    build("gcc", "view.o", ["-mtls-dialect=gnu2"],
          "extern __thread volatile int drops; volatile int *view(void) { return &drops; }")
    files = ["to.o", "from.o", "view.o", "state.so"]
    expected = [57, 42, 44, 44, 50, 50]
    for i, mode in enumerate([[], ["-z", "pack-relative-relocs"]]):
        out = Path(f"class-{i}")
        opts = [*mode, "-z", "relro", "-rpath", "$ORIGIN", *ARGS, *files]
        link(ref, out, opts)
        statuses(out, expected)
        require("__cxa_thread_atexit@CXXABI_1.3.7" in run("readelf", "-Wr", out), "lost destructor")
        class_collisions(ref, out, opts)
        if not i:
            descriptors(ref, out, opts, True)
    for driver in drivers:
        run("g++", driver, "-pie", "-Wl,-rpath,$ORIGIN", "-o", "other", *files)
        statuses(Path("other"), expected)
        run(ref, "--compare-unwind", "other", *opts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default="clang")
    args = parser.parse_args()
    ref = args.ref.resolve()
    bald = args.bald.resolve() if args.bald else None
    drivers = ["-fuse-ld=bfd"] + (["-B./bin/"] if bald else [])
    with tempfile.TemporaryDirectory() as root, chdir(root):
        if bald:
            Path("bin").mkdir()
            Path("bin/ld").symlink_to(bald)
        build("gcc", "vars.o", [], VARIABLES)
        link(ref, "state.so", ["-shared", "-soname", "state.so", "vars.o"])
        conditional(ref, drivers)
        classes(ref, args.clang, drivers)
        mixed(ref, args.clang, drivers)
    print("Imported TLS survived C++ and Rust unwinding, typed catches and thread-local destruction")


if __name__ == "__main__":
    main()
