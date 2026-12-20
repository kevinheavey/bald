//! Long-mode instructions in ELFCLASS32 objects (the x86-64 x32 ABI).
use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_host_tools::gnu_ld;

const TARGET: &str = "x86_64-linux-gnux32";

#[test]
fn vdso_page_below_zero_uses_a_signed_displacement() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf", "llvm-objcopy"], true) else { return };
    let obj = t.obj_for(
        "page",
        TARGET,
        &[],
        ".text\n.globl _start\n.hidden hvclock_page\n_start: leaq hvclock_page(%rip), %rax\nret\n",
    );
    // Linux maps data pages at negative offsets from the x32 vDSO.
    t.write(
        "vdso.lds",
        r#"
        OUTPUT_FORMAT("elf32-x86-64")
        OUTPUT_ARCH(i386:x64-32)
        SECTIONS { . = 0; hvclock_page = . - 4096; .text 0x400 : { *(.text) } }
    "#,
    );
    for linker in [gnu_ld(), t.bald("ld.bfd"), t.bald("ld.lld")] {
        t.link_ok(&linker, &["-m", "elf32_x86_64", "-shared", "-T", "vdso.lds", &obj]);
        assert_eq!(t.symbol_value("hvclock_page"), 0xfffff000);
        assert_eq!(t.dump(".text"), [0x48, 0x8d, 0x05, 0xf9, 0xeb, 0xff, 0xff, 0xc3]);
        assert!(!t.readelf("-rW").contains("R_X86_64"));
    }
}

#[test]
fn positive_and_negative_pc_targets_with_the_same_low_word_are_distinct() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf", "llvm-objcopy"], true) else { return };
    let obj = t.obj_for("pc", TARGET, &[], ".text\n.globl _start\n_start: .long ext - .\n");
    for linker in [gnu_ld(), t.bald("ld.bfd")] {
        let args = ["-melf32_x86_64", "-Ttext", "0x401000", &obj];
        t.link_ok(&linker, &[&args[..], &["--defsym=ext=-128"]].concat());
        assert_eq!(t.symbol_value("ext"), 0xffffff80);
        assert_eq!(t.dump(".text"), (-128_i32 - 0x401000).to_le_bytes());
        t.link_fails(&linker, &[&args[..], &["--defsym=ext=0xffffff80"]].concat(), "R_X86_64_PC32");
    }
}

#[test]
fn partial_links_keep_elf32_rela_and_reject_other_x86_abis() {
    let Some(t) = AsmLinks::ready(&["clang", "llvm-objcopy"], false) else { return };
    let obj = t.obj_for("x32", TARGET, &[], ".text\ncall ext@PLT\n");
    let i386 = t.obj_for("i386", "i386-linux-gnu", &[], ".text\nnop\n");
    for linker in [t.bald("ld.lld"), t.bald("ld.bfd")] {
        let data = t.link_to_ok(&linker, "out", &["-r", &obj], false);
        assert_eq!(data[4], 1); // ELFCLASS32
        assert_eq!(&data[18..20], &[62, 0]); // EM_X86_64
        let rela = t.dump(".rela.text");
        assert_eq!(rela.len(), 12);
        assert_eq!(rela[4], 4); // R_X86_64_PLT32
        assert_eq!(rela[8..], (-4_i32).to_le_bytes());
        for other in ["entry.o", &i386] {
            for pair in [[&obj[..], other], [other, &obj]] {
                assert!(!t.link(&linker, &["-r", pair[0], pair[1]]).status.success());
            }
        }
    }
}

fn word(bytes: &[u8]) -> u32 {
    u32::from_le_bytes(bytes[..4].try_into().unwrap())
}

#[test]
fn four_byte_pointers_eight_byte_jump_slots_and_wide_relative_relocations() {
    let Some(t) = AsmLinks::ready(&["clang", "llvm-objcopy", "readelf"], true) else { return };
    let obj = t.obj_for(
        "dso",
        TARGET,
        &[],
        r#"
        .text
        call foo@PLT
        call bar@PLT
        .data
        .balign 8
        here:
        .long here
        .long here
        .quad here + 4
        .long ext
        .quad ext
    "#,
    );
    for linker in [gnu_ld(), t.bald("ld.bfd")] {
        for packed in [false, true] {
            let mut args = vec!["-melf32_x86_64", "-shared", &obj];
            if packed {
                args.extend(["-z", "pack-relative-relocs"]);
            }
            t.link_ok(&linker, &args);
            let jump = t.dump(".rela.plt");
            assert_eq!(jump.len(), 24);
            assert_eq!(jump[4], 7);
            assert_eq!(jump[16], 7);
            assert_eq!(word(&jump[12..]) - word(&jump), 8);
            let data = t.symbol_value("here") as u32;
            let rela = t.dump(".rela.dyn");
            let mut words = 0;
            let mut wide = 0;
            let mut pointers = 0;
            let (entries, tail) = rela.as_chunks::<12>();
            assert!(tail.is_empty());
            for entry in entries {
                match entry[4] {
                    8 => words += 1,     // R_X86_64_RELATIVE
                    10 => pointers += 1, // R_X86_64_32
                    38 => {
                        wide += 1; // R_X86_64_RELATIVE64 has symbol index zero.
                        assert_eq!(word(entry), data + 8);
                        assert_eq!(word(&entry[4..]), 38);
                        assert_eq!(word(&entry[8..]), data + 4);
                    }
                    kind => panic!("unexpected relocation {kind}"),
                }
            }
            assert_eq!((words, wide, pointers), (if packed { 0 } else { 2 }, 1, 2));
            if packed {
                let relr = t.dump(".relr.dyn");
                assert_eq!(word(&relr), data);
                assert_eq!(word(&relr[4..]), 3); // Just the second 32-bit pointer.
            }
        }
    }
}

#[test]
fn marked_jump_slots_name_their_own_plt_instructions() {
    let Some(t) = AsmLinks::ready(&["clang", "llvm-objcopy"], true) else { return };
    let obj = t.obj_for("mark", TARGET, &[], ".text\ncall foo@PLT\ncall bar@PLT\n");
    for linker in [gnu_ld(), t.bald("ld.bfd")] {
        t.link_ok(&linker, &["-melf32_x86_64", "-shared", "-z", "mark-plt", &obj]);
        let dynamic = t.dump(".dynamic");
        let tag = |key| {
            let entry = dynamic.as_chunks::<8>().0.iter().find(|e| word(&e[..]) == key).unwrap();
            word(&entry[4..])
        };
        let plt = tag(0x7000_0000);
        assert_eq!(tag(0x7000_0001), 48);
        assert_eq!(tag(0x7000_0003), 16);
        let rela = t.dump(".rela.plt");
        assert_eq!(word(&rela[8..]), plt + 16);
        assert_eq!(word(&rela[20..]), plt + 32);
    }
}

#[test]
fn tls_rewrites_respect_x32_instruction_lengths() {
    let Some(t) = AsmLinks::ready(&["clang", "llvm-objcopy"], true) else { return };
    let obj = t.obj_for(
        "tls",
        TARGET,
        &[],
        r#"
        .section .tdata,"awT",@progbits
        .globl tls
        tls: .long 1
        .text
        .globl _start
        _start:
        leaq tls@tlsgd(%rip), %rdi
        .byte 0x66,0x66,0x48
        call __tls_get_addr@PLT
        leal tls@tlsdesc(%rip), %eax
        call *tls@tlscall(%eax)
        ret
    "#,
    );
    let args = ["-melf32_x86_64", &obj];
    t.link_ok(&gnu_ld(), &args);
    let expected = t.dump(".text");
    assert_eq!(expected.len(), 26);
    for linker in [t.bald("ld.bfd"), t.bald("ld.lld")] {
        t.link_ok(&linker, &args);
        assert_eq!(t.dump(".text"), expected);
    }
}
