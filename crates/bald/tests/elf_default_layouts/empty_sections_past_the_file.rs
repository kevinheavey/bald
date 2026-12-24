#![cfg(target_os = "linux")]
//! A program without data whose only writable sections have no bytes in the
//! file: GNU ld keeps their offsets inside the file. Bald as ld.bfd left them
//! on the next page, past its end, where GNU strip refuses the section and
//! llvm-strip the section or the PT_TLS.
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_host_tools::elf_image::{Image, PT_TLS, SHF_ALLOC};

const EXIT: &str = ".text\n.globl _start\n_start: xor %edi, %edi\n mov $60, %eax\n syscall\n";

#[test]
fn sections_without_bytes_keep_offsets_inside_the_file() {
    for (name, section) in [
        (".init_array", ".section .init_array,\"aw\",@init_array\n"),
        (".fini_array", ".section .fini_array,\"aw\",@fini_array\n.balign 8\n"),
        (".tbss", ".section .tbss,\"awT\",@nobits\nx: .skip 8\n"),
        (".tbss", ".section .tbss,\"awT\",@nobits\n.balign 64\nx: .skip 8\n"),
    ] {
        for flags in [&[][..], &["-z", "relro"], &["-z", "noseparate-code"]] {
            let Some(mut t) = TestDir::x86_64() else { return };
            t.add_source("a.s", &format!("{EXIT}{section}.section .note.GNU-stack,\"\",@progbits\n"));
            let out = t.link_ok(&[&["-flavor", "ld.bfd", "-static"], flags].concat());
            let len = std::fs::metadata(&out).unwrap().len();
            let image = Image::read(&out);
            assert!(image.has(name), "{name} {flags:?}");
            for s in image.sections.iter().filter(|s| s.flags & SHF_ALLOC != 0) {
                assert!(s.offset <= len, "{} at {:#x} of {len:#x} bytes, {flags:?}", s.name, s.offset);
            }
            for s in image.segments.iter().filter(|s| s.kind == PT_TLS) {
                assert!(s.offset <= len, "PT_TLS at {:#x} of {len:#x} bytes, {flags:?}", s.offset);
                assert_eq!(s.offset % s.align, s.vaddr % s.align, "{flags:?}");
            }
        }
    }
}
