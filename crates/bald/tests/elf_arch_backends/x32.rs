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

/// A library for an x32 program: a function, a variable and what a program
/// needs to compare addresses.
fn x32_library(t: &AsmLinks) -> String {
    let lib = t.obj_for(
        "lib",
        TARGET,
        &[],
        ".text\n.globl f\n.type f, @function\nf: ret\n.size f, .-f\n\
         .data\n.globl d\n.type d, @object\n.size d, 4\nd: .long 7\n",
    );
    t.link_to_ok(&gnu_ld(), "lib.so", &["-melf32_x86_64", "-shared", "-soname", "lib.so", &lib], false);
    t.path("lib.so").to_str().unwrap().to_owned()
}

/// The dynamic relocations of the last output, by type.
fn relocation_types(t: &AsmLinks) -> Vec<u8> {
    let mut found: Vec<u8> = [".rela.dyn", ".rela.plt"]
        .iter()
        .flat_map(|name| t.dump(name).chunks(12).map(|r| r[4]).collect::<Vec<_>>())
        .collect();
    found.sort_unstable();
    found
}

/// Code and read-only data at a fixed address name a library's function and
/// variable by 32-bit words. The program answers with a PLT entry and a copy,
/// as x86-64 does for its own pointers. Bald asked for a text relocation.
#[test]
fn fixed_address_words_naming_a_library_take_a_plt_entry_or_a_copy() {
    let Some(t) = AsmLinks::ready(&["clang", "llvm-objcopy", "readelf"], true) else { return };
    let lib = x32_library(&t);
    let obj = t.obj_for(
        "main",
        TARGET,
        &[],
        ".text\n.globl _start\n_start: movl $f, %eax\nmovl $d, %eax\nret\n.section .rodata,\"a\"\n.long f\n",
    );
    for linker in [gnu_ld(), t.bald("ld.bfd"), t.bald("ld.lld")] {
        t.link_ok(
            &linker,
            &["-melf32_x86_64", "-z", "text", "-dynamic-linker", "/libx32/ld-linux-x32.so.2", &obj, &lib],
        );
        assert_eq!(relocation_types(&t), [5, 7], "a copy and a jump slot from {linker:?}");
        let code = t.dump(".text");
        assert_eq!(word(&t.dump(".rodata")), word(&code[1..]), "one address for f");
        assert_ne!(word(&code[1..]), 0);
        assert_ne!(word(&code[6..]), 0);
    }
}

/// PC-relative accesses of a PIE to a library's function and variable also
/// take a PLT entry and a copy. Bald left the code to the loader, whose
/// relocation cannot reach a library loaded far away.
#[test]
fn pie_code_naming_a_library_has_no_text_relocations() {
    let Some(t) = AsmLinks::ready(&["clang", "llvm-objcopy", "readelf"], true) else { return };
    let lib = x32_library(&t);
    let obj = t.obj_for("main", TARGET, &[], ".text\n.globl _start\n_start: movl d(%rip), %eax\ncall f@PLT\nret\n");
    for linker in [gnu_ld(), t.bald("ld.bfd"), t.bald("ld.lld")] {
        t.link_ok(&linker, &["-melf32_x86_64", "-pie", "-dynamic-linker", "/libx32/ld-linux-x32.so.2", &obj, &lib]);
        assert_eq!(relocation_types(&t), [5, 7], "a copy and a jump slot from {linker:?}");
    }
}

/// A PIE's pointer to its own indirect function needs R_X86_64_IRELATIVE.
/// Bald stored the link-time address of the PLT entry and no relocation.
#[test]
fn pie_pointers_to_own_ifuncs_are_relocated() {
    let Some(t) = AsmLinks::ready(&["clang", "llvm-objcopy", "readelf"], true) else { return };
    let obj = t.obj_for(
        "main",
        TARGET,
        &[],
        ".text\n.globl _start\n_start: movq pick@GOTPCREL(%rip), %rax\nret\n\
         .globl pick\n.type pick, @gnu_indirect_function\npick: ret\n.data\n.balign 4\n.globl pointer\npointer: .long pick\n",
    );
    for linker in [gnu_ld(), t.bald("ld.bfd"), t.bald("ld.lld")] {
        t.link_ok(&linker, &["-melf32_x86_64", "-pie", "-dynamic-linker", "/libx32/ld-linux-x32.so.2", &obj]);
        let pointer = t.symbol_value("pointer") as u32;
        let records = t.dump(".rela.dyn");
        let kinds: Vec<u8> = records.chunks(12).filter(|r| word(r) == pointer).map(|r| r[4]).collect();
        assert!(kinds == [37] || kinds == [8], "{linker:?} leaves the pointer to {kinds:?}");
    }
}

/// A fixed-address program takes its own indirect function's address from a
/// read-only word and from the GOT. Both name the PLT entry: Bald's GOT slot
/// held the resolver's answer, so the two pointers compared unequal.
#[test]
fn fixed_address_words_and_got_loads_share_one_ifunc_address() {
    let Some(t) = AsmLinks::ready(&["clang", "llvm-objcopy", "readelf"], true) else { return };
    let obj = t.obj_for(
        "main",
        TARGET,
        &[],
        ".text\n.globl _start\n_start: addl pick@GOTPCREL(%rip), %eax\ncall pick@PLT\n\
         .globl pick\n.type pick, @gnu_indirect_function\npick: ret\n\
         .section .rodata,\"a\"\n.long pick\n",
    );
    for linker in [gnu_ld(), t.bald("ld.bfd"), t.bald("ld.lld")] {
        t.link_ok(&linker, &["-melf32_x86_64", "-static", &obj]);
        let code = t.dump(".text");
        let address = word(&t.dump(".rodata"));
        let loaded = if code[0] == 0x03 {
            // The slot's address follows from the field at byte 2 of the load.
            let slot = (t.symbol_value("_start") as u32).wrapping_add(6).wrapping_add(word(&code[2..]));
            let got = t.readelf("-SW");
            let start = got
                .lines()
                .find_map(|line| line.split_once("] .got ")?.1.split_whitespace().nth(1))
                .map(|start| u32::from_str_radix(start, 16).unwrap());
            start
                .and_then(|start| slot.checked_sub(start))
                .and_then(|offset| t.dump(".got").get(offset as usize..).filter(|rest| rest.len() >= 4).map(word))
        } else {
            // Relaxed to an immediate: `addl $pick, %eax`.
            Some(word(&code[2..]))
        };
        assert_eq!(loaded, Some(address), "{linker:?}: the GOT load and the word name one address");
    }
}

/// `_TLS_MODULE_BASE_` and `x@dtpoff` relax together, as GCC's `gnu2` dialect
/// uses them. GNU mode subtracted the TLS block's size in both, so the code
/// reached memory before the block.
#[test]
fn relaxed_module_base_and_offset_add_up_to_the_thread_offset() {
    let Some(t) = AsmLinks::ready(&["clang", "llvm-objcopy"], true) else { return };
    let obj = t.obj_for(
        "tls",
        TARGET,
        &[],
        ".text\n.globl _start\n_start:\nleaq _TLS_MODULE_BASE_@tlsdesc(%rip), %rax\n\
         call *_TLS_MODULE_BASE_@tlscall(%eax)\nmovl x@dtpoff(%rax), %ecx\n\
         .section .tdata,\"awT\",@progbits\n.quad 0\nx: .long 5\n\
         .section .tbss,\"awT\",@nobits\n.zero 20\n",
    );
    for linker in [gnu_ld(), t.bald("ld.bfd"), t.bald("ld.lld")] {
        for mode in [&["-static"][..], &["-pie"]] {
            t.link_ok(&linker, &[&["-melf32_x86_64", &obj][..], mode].concat());
            let code = t.dump(".text");
            assert_eq!(code[..3], [0x48, 0xc7, 0xc0], "movq $base, %rax");
            let field = word(&code[code.len() - 4..]);
            assert_eq!(word(&code[3..]).wrapping_add(field) as i32, 8 - 32, "{linker:?} {mode:?}");
        }
    }
}

/// RELR takes a word's addend from the word. A PIE's pointers to a copied
/// variable and to a function with a PLT entry held zero, so they pointed at
/// the start of the image.
#[test]
fn packed_relative_words_hold_the_address_of_a_copy_or_plt_entry() {
    let Some(t) = AsmLinks::ready(&["clang", "llvm-objcopy", "readelf"], true) else { return };
    let lib = x32_library(&t);
    let obj = t.obj_for(
        "main",
        TARGET,
        &[],
        ".text\n.globl _start\n_start: movl d(%rip), %eax\nleal f(%rip), %ecx\nret\n\
         .data\n.balign 4\n.long d, f\n",
    );
    for linker in [t.bald("ld.bfd"), t.bald("ld.lld")] {
        let args = ["-melf32_x86_64", "-pie", "-z", "pack-relative-relocs", "-dynamic-linker", "/ld.so", &obj, &lib];
        t.link_ok(&linker, &args);
        assert!(!t.dump(".relr.dyn").is_empty(), "{linker:?} packs the words");
        let data = t.dump(".data");
        let code = t.dump(".text");
        let start = t.symbol_value("_start") as u32;
        assert_eq!(word(&data), start.wrapping_add(6).wrapping_add(word(&code[2..])), "{linker:?}: the copy");
        assert_eq!(
            word(&data[4..]),
            start.wrapping_add(12).wrapping_add(word(&code[8..])),
            "{linker:?}: the PLT entry"
        );
    }
}
