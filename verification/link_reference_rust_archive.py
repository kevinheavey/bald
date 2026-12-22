"""Rust metadata in ELF archive members and non-allocated GNU notes."""

from pathlib import Path
import struct

from link_reference_properties import FEATURE, annotated, inspect, program_rows, section
from link_reference_sections import stripped
from link_reference_static import images
from link_reference_tools import assemble, named_sections, require, run, symbols


def metadata(ref, producers):
    # Keep this case even on rustc versions without a property note in lib.rmeta.
    start = annotated("meta-main", """
        .global _start
        _start: mov $42,%edi; mov $60,%eax; syscall
    """, [(FEATURE, 3)])
    note = annotated("meta-input", """
        .section .rmeta,"e",@progbits
        .ascii "UNLOADED_METADATA"
    """, [(FEATURE, 3)])
    data = bytearray(Path(note).read_bytes())
    sh = section(data)
    struct.pack_into("<Q", data, sh+8, 0)
    Path(note).write_bytes(data)
    for _, path in images(ref, producers, "meta-note", [start, note], 42):
        inspect(path, [(FEATURE, 3)])
        require(b"UNLOADED_METADATA" not in path.read_bytes(), path)
        stripped(ref, path, [start, note])
    off, = struct.unpack_from("<Q", data, sh+24)
    for field in [sh+4, sh+8, sh+48, off+12, off+20, off+28]:
        broken = data.copy()
        broken[field] ^= 1
        Path("invalid-meta.o").write_bytes(broken)
        run(ref, "-o", "bad-meta", start, "invalid-meta.o", failure="property")
        require(not Path("bad-meta").exists(), "malformed metadata property")


def check_rust_archive(ref, producers):
    metadata(ref, producers)
    entry = assemble("rlib-main", """
        .global _start
        _start: call answer; mov %eax,%edi; mov $60,%eax; syscall
    """)
    library = "libanswer.rlib"
    run("rustc", "--crate-type=rlib", "--crate-name=answer", "--edition=2021",
        "-Cpanic=abort", "-Crelocation-model=static", "-Cforce-unwind-tables=no",
        "-Copt-level=3", "-o", library, "-", source="""
            #![no_std]
            #[no_mangle]
            pub static EXTRA: u32 = 16;
            #[no_mangle]
            pub extern "C" fn answer() -> u32 {
                26 + unsafe { core::ptr::read_volatile(&EXTRA) }
            }
        """)
    require("lib.rmeta" in run("ar", "t", library).splitlines(), library)
    for case, inputs in [
        ("lazy", [entry, library]),
        ("whole", [entry, "--whole-archive", library, "--no-whole-archive"]),
        ("gc", ["--gc-sections", entry, library]),
    ]:
        # GNU ld 2.42 infers an executable stack from the missing
        # .note.GNU-stack in rustc's metadata members under --whole-archive.
        flags = ("-z", "noexecstack") if case == "whole" else ()
        for tool, path in images(ref, producers, "rlib-"+case, inputs, 42, bfd_flags=flags):
            data = path.read_bytes()
            names = symbols(path)
            require("answer" in names and "EXTRA" in names, path)
            for name in [".rmeta", ".rmeta-link", ".llvmbc", ".llvmcmd"]:
                require(not list(named_sections(data, name)), (name, path))
            inspect(path, [])
            stripped(ref, path, inputs)
            if case == "whole" and tool == "ld.bfd":
                stack, = program_rows(data, 0x6474e551)
                changed = bytearray(data)
                changed[stack+4] |= 1
                bad = Path("rlib-execstack")
                bad.write_bytes(changed)
                run(ref, "--audit", bad, *inputs, failure="observed bytes or load map")
                stripped(ref, bad, inputs, failure="observed bytes or load map")
    print("Rust rlib extraction, whole archives and non-allocated GNU property checks passed")
