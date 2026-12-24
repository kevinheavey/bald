#![cfg(target_os = "linux")]
//! bfd decompresses a legacy `.zdebug_*` section only when it starts with
//! its "ZLIB" header, and keeps an empty or raw one as it is (LLD links it
//! too).
use bald_test_support_base::elf_core::{TestDir, run};

#[test]
fn a_raw_zdebug_section_links() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "e.s",
        ".text\n.globl _start\n_start: ret\n.section .zdebug_empty,\"\",@progbits\n\
         .section .zdebug_raw,\"\",@progbits\n.byte 1, 2, 3, 4\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    for personality in ["ld.bfd", "ld.lld"] {
        t.link_ok(&["-flavor", personality]);
    }
}

/// The program reads a loaded section as the file has it, whatever its name.
/// GNU ld 2.42 and LLD 18 keep the bytes and the name.
#[test]
fn a_loaded_zdebug_section_is_not_compressed() {
    let Some(mut t) = TestDir::x86_64() else { return };
    // The stream holds "hello" three times.
    let stream = "0x78,0x9c,0xcb,0x48,0xcd,0xc9,0xc9,0x67,0xc8,0x40,0x22,0x01,0x3e,0x2b,0x06,0x3d";
    t.add_source(
        "e.s",
        &format!(
            ".text\n.globl _start\n_start: lea s(%rip),%rsi\nmov $1,%edi\nmov $4,%edx\nmov $1,%eax\nsyscall\n\
             mov $60,%eax\nxor %edi,%edi\nsyscall\n.section .zdebug_x,\"a\",@progbits\n\
             s: .ascii \"ZLIB\"\n.quad 0x1200000000000000\n.byte {stream}\n\
             .section .zdebug_y,\"a\",@progbits\n.ascii \"ZLIB and no stream\"\n\
             .section .note.GNU-stack,\"\",@progbits\n"
        ),
    );
    for personality in ["ld.bfd", "ld.lld"] {
        let exe = t.link_ok(&["-flavor", personality]);
        assert_eq!(run(&exe).stdout, b"ZLIB", "{personality}");
        let bytes = std::fs::read(&exe).unwrap();
        assert!(bytes.windows(10).any(|part| part == b".zdebug_x\0"), "{personality}");
    }
}

/// i386 keeps an addend in the bytes of such a section.
#[test]
fn a_loaded_zdebug_section_keeps_its_addends_on_i386() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.compile(
        "e.s",
        ".text\n.globl _start\n_start: ret\n.section .zdebug_x,\"a\",@progbits\n.ascii \"ZLIB\"\n.long ext+0x33\n\
         .section .note.GNU-stack,\"\",@progbits\n",
        &["-m32"],
    );
    for personality in ["ld.bfd", "ld.lld"] {
        let exe = t.link_ok(&["-flavor", personality, "-m", "elf_i386", "--defsym=ext=0x11220000"]);
        let bytes = std::fs::read(&exe).unwrap();
        assert!(bytes.windows(8).any(|part| part == b"ZLIB\x33\x00\x22\x11"), "{personality}");
    }
}
