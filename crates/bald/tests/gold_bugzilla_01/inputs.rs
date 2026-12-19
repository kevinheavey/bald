//! Unusual inputs: many files, odd `.eh_frame`, binary blobs, archives,
//! merge sections, empty sections and shared objects in `-r`.

use super::*;

const START: &str = ".text\n.globl _start\n_start:\n  ret\n.section .note.GNU-stack,\"\",@progbits\n";

/// Gold PR 5990: gold kept every input file open and ran out of file
/// descriptors when linking more than `ulimit -n` objects. A link with more
/// inputs than the descriptor limit must still succeed.
#[test]
fn pr_5990_more_inputs_than_file_descriptors() {
    let Some(f) = Fixture::native(&["as", "sh"]) else { return };
    f.asm("start", START);
    let piece = f.asm("piece", ".data\nlocal_word: .quad 1\n.section .note.GNU-stack,\"\",@progbits\n");
    let mut args = vec!["-o".to_string(), "many".into(), "start.o".into()];
    for i in 0..300 {
        let name = format!("p{i}.o");
        std::fs::copy(&piece, f.path(&name)).unwrap();
        args.push(name);
    }
    let out = f
        .command("sh")
        .arg("-c")
        .arg("ulimit -n 64 && exec \"$0\" \"$@\"")
        .arg(f.bald("ld.gold"))
        .args(&args)
        .output()
        .unwrap();
    assert!(out.status.success(), "link of 300 objects under ulimit -n 64 failed:\n{}", stderr(&out));
    let (_, _, size) = f.section("many", ".data").expect(".data");
    assert_eq!(size, 300 * 8, "every object's .data must be linked");
}

/// Gold PR 6048: gold crashed on objects from g++ 2.95, whose `.eh_frame`
/// CIEs use the old "eh" augmentation it cannot parse, when no
/// `.eh_frame_hdr` was requested. GNU ld and fixed gold link such objects,
/// copying the unrecognised `.eh_frame` through. ld.lld, whose rules Bald
/// follows under the gold name, links it too but cannot build an
/// `.eh_frame_hdr` from it, and refuses it with `--eh-frame-hdr`.
#[test]
fn pr_6048_old_eh_augmentation_links() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm(
        "eh",
        r#"
.text
.globl _start
_start:
  ret
.section .eh_frame,"a",@progbits
.Lcie:
  .long .Lcie_end - .Lcie_start
.Lcie_start:
  .long 0
  .byte 1
  .string "eh"
  .quad 0
  .uleb128 1
  .sleb128 -8
  .byte 16
  .byte 0x0c, 7, 8
  .balign 8
.Lcie_end:
  .long .Lfde_end - .Lfde_start
.Lfde_start:
  .long .Lfde_start - .Lcie
  .quad _start
  .quad 1
  .balign 8
.Lfde_end:
  .long 0
.section .note.GNU-stack,"",@progbits
"#,
    );
    for (flags, lld) in [(&[][..], true), (&[][..], false), (&["--eh-frame-hdr"][..], false)] {
        let args = [flags, &["-o", "eh", "eh.o"]].concat();
        let out = if lld { f.gold(&args) } else { f.bfd(&args) };
        assert!(out.status.success(), "link with {flags:?} failed:\n{}", stderr(&out));
        let (_, _, size) = f.section("eh", ".eh_frame").expect("output .eh_frame");
        assert!(size >= 0x30, ".eh_frame lost the CIE/FDE: size {size:#x}");
    }
    assert!(!f.gold(&["--eh-frame-hdr", "-o", "eh", "eh.o"]).status.success());
}

/// Gold PR 6584: gold gave the `.data` section it makes for a `-b binary`
/// input an alignment larger than 1, so the blob was padded away from the
/// preceding data (the kernel's piggy.o then failed to decompress). As in
/// GNU ld, the blob must have alignment 1 and follow the previous byte.
#[test]
fn pr_6584_binary_input_data_has_alignment_one() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.write("blob.bin", "ABC");
    f.asm("one", ".data\n.byte 0x11\n.text\n.globl _start\n_start: ret\n.section .note.GNU-stack,\"\",@progbits\n");
    f.gold_ok(&["-o", "out", "one.o", "-b", "binary", "blob.bin"]);
    let (data, _, _) = f.section("out", ".data").expect(".data");
    let start = f.symbol("out", "_binary_blob_bin_start").expect("blob start symbol");
    assert_eq!(start, data + 1, "blob must directly follow the one-byte .data of one.o");
    assert_eq!(f.section_bytes("out", ".data"), b"\x11ABC");
}

/// Gold PR 6585: a typo made `-u SYMBOL` unreachable for 32-bit
/// little-endian targets. On i386, `-u` must pull the defining archive
/// member into the link.
#[test]
fn pr_6585_undefined_option_on_i386_pulls_member() {
    let Some(f) = Fixture::new(&["as", "ar"]) else { return };
    f.asm32("s32", ".text\n.globl _start\n_start: ret\n");
    let member = f.asm32("p32", ".text\n.globl pulled\npulled: ret\n");
    f.archive("lib32.a", &[&member]);
    f.gold_ok(&["-m", "elf_i386", "-u", "pulled", "-o", "with", "s32.o", "lib32.a"]);
    assert!(f.symbol("with", "pulled").is_some(), "-u pulled did not extract the member");
    f.gold_ok(&["-m", "elf_i386", "-o", "without", "s32.o", "lib32.a"]);
    assert!(f.symbol("without", "pulled").is_none(), "member extracted without -u");
}

/// Gold PR 6658: gold crashed (or asserted) on a relocation with a negative
/// addend against a symbol in a string-merge section. The reference must
/// resolve to the merged symbol's address plus the addend.
#[test]
fn pr_6658_negative_addend_against_merged_string() {
    let Some(f) = Fixture::native(&["gcc", "as"]) else { return };
    f.asm(
        "dup",
        ".section .rodata.str1.1,\"aMS\",@progbits,1\n.string \"defg\"\n.string \"xyz\"\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    f.asm(
        "neg",
        ".section .rodata.str1.1,\"aMS\",@progbits,1\n.Labc: .string \"abc\"\n.Ldef: .string \"defg\"\n\
         .data\n.balign 8\n.globl ptr\nptr: .quad .Ldef - 4\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    f.write(
        "main.c",
        "#include <stdio.h>\nextern const char *ptr;\nint main(void) { printf(\"%s\\n\", ptr + 4); return 0; }\n",
    );
    for (exe, pie) in [("nopie", "-no-pie"), ("pie", "-pie")] {
        f.driver_link_ok("gcc", &[pie, "main.c", "dup.o", "neg.o", "-o", exe]);
        let out = f.exec(exe);
        assert_eq!(stdout(&out), "defg\n", "{exe}: wrong merged-string address");
    }
}

/// Gold PR 10147: an archive member with an empty `.gnu.warning.SYMBOL`
/// section made gold hit an internal error in `make_view` when linking
/// `-shared --whole-archive`. Such members must link.
#[test]
fn pr_10147_empty_gnu_warning_section_links() {
    let Some(f) = Fixture::native(&["as", "ar"]) else { return };
    let warn = f.asm(
        "warn",
        ".text\n.globl snd_old\n.type snd_old,@function\nsnd_old: ret\n.globl snd_user\nsnd_user: jmp snd_old@PLT\n\
         .section .gnu.warning.snd_old,\"\",@progbits\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    f.archive("libw.a", &[&warn]);
    f.gold_ok(&["-shared", "-o", "libw.so", "--whole-archive", "libw.a"]);
    assert!(f.readelf(&["--dyn-syms"], "libw.so").contains("snd_user"));
    f.asm("use", ".text\n.globl _start\n_start: call snd_old\n.section .note.GNU-stack,\"\",@progbits\n");
    f.gold_ok(&["-o", "use", "use.o", "warn.o"]);
}

/// Gold PR 10237: `-r` with a shared object input gave an error followed
/// by an internal error in `dynsym_index`, and `-V` with no inputs was a
/// fatal error. `-r` with a DSO must fail cleanly; `-V` alone must succeed.
#[test]
fn pr_10237_relocatable_with_shared_object_fails_cleanly() {
    let Some(f) = Fixture::native(&["gcc", "as"]) else { return };
    f.write("shared.c", "");
    f.run_ok("gcc", &["-shared", "-fPIC", "-o", "libfoo.so", "shared.c"]);
    let text = rejected(&f.gold(&["-r", "libfoo.so", "-o", "r.o"]), "-r with a shared object");
    assert!(!text.contains("internal error"), "{text}");
    let version = f.gold(&["-V"]);
    assert!(version.status.success(), "-V without inputs failed:\n{}", stderr(&version));
    assert!(!stdout(&version).is_empty(), "-V printed nothing");
}

/// Gold PR 10244: an object with an empty SHF_ALLOC `.rela.text` (from IBM
/// PurifyPlus) caused an internal error in `relocate_sections`. Empty
/// relocation sections must be skipped and the other relocations applied.
#[test]
fn pr_10244_empty_alloc_relocation_section() {
    let Some(f) = Fixture::native(&["yaml2obj"]) else { return };
    f.write(
        "pure.yaml",
        r#"--- !ELF
FileHeader:
  Class: ELFCLASS64
  Data: ELFDATA2LSB
  Type: ET_REL
  Machine: EM_X86_64
Sections:
  - Name: .text
    Type: SHT_PROGBITS
    Flags: [ SHF_ALLOC, SHF_EXECINSTR ]
    AddressAlign: 4
    Content: ''
  - Name: .init
    Type: SHT_PROGBITS
    Flags: [ SHF_ALLOC, SHF_EXECINSTR ]
    AddressAlign: 1
    Content: 'e800000000c3'
  - Name: .fini
    Type: SHT_PROGBITS
    Flags: [ SHF_ALLOC, SHF_EXECINSTR ]
    AddressAlign: 1
    Content: 'c3'
  - Name: .rela.text
    Type: SHT_RELA
    Flags: [ SHF_ALLOC ]
    Link: .symtab
    Info: .text
    AddressAlign: 8
    Relocations: []
  - Name: .rela.init
    Type: SHT_RELA
    Flags: [ SHF_ALLOC ]
    Link: .symtab
    Info: .init
    AddressAlign: 8
    Relocations:
      - Offset: 1
        Symbol: helper
        Type: R_X86_64_PC32
        Addend: -4
Symbols:
  - Name: _start
    Type: STT_FUNC
    Section: .init
    Binding: STB_GLOBAL
  - Name: helper
    Type: STT_FUNC
    Section: .fini
    Binding: STB_GLOBAL
"#,
    );
    f.run_ok("yaml2obj", &["pure.yaml", "-o", "pure.o"]);
    f.gold_ok(&["-o", "pure", "pure.o"]);
    let start = f.symbol("pure", "_start").expect("_start");
    let helper = f.symbol("pure", "helper").expect("helper");
    let (init, _, _) = f.section("pure", ".init").expect(".init");
    assert_eq!(init, start);
    let bytes = f.section_bytes("pure", ".init");
    let disp = i32::from_le_bytes(bytes[1..5].try_into().unwrap());
    assert_eq!(start as i64 + 5 + i64::from(disp), helper as i64, "call in .init not relocated to helper");
}
