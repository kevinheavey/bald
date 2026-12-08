use super::*;

const HEADER: &str =
    "--- !ELF\nFileHeader:\n  Class: ELFCLASS64\n  Data: ELFDATA2LSB\n  Type: ET_REL\n  Machine: EM_X86_64\n";

/// LLD #235193: `ld.lld -r` segfaulted in addOrphanSections on a second
/// same-named section with SHF_LINK_ORDER and `sh_link = 0` that an empty
/// relocation section targets. GNU ld accepts the object.
#[test]
fn lld_235193_relocatable_link_order_section_with_zero_link_does_not_crash() {
    if !host_has(&["yaml2obj", "readelf"]) {
        return;
    }
    let t = TestDir::new();
    let object = yaml(
        &t,
        "t",
        &format!(
            "{HEADER}Sections:\n  - Name: .meta\n    Type: SHT_PROGBITS\n    Content: '41'\n  \
             - Name: '.meta (1)'\n    Type: SHT_PROGBITS\n    Flags: [ SHF_LINK_ORDER ]\n    Link: 0\n    \
             Content: '42'\n  - Name: .rela.meta\n    Type: SHT_RELA\n    Info: '.meta (1)'\n"
        ),
    );
    link_ok(&t, &["-r", &object, "-o", "out.o"]);
    let headers = readelf(&t, &["-SW"], "out.o");
    assert!(headers.contains(".meta"), "{headers}");
}

/// LLD #235965: a `.debug_info` of type SHT_NOBITS made ld.lld read DWARF
/// from a null pointer while printing an undefined-symbol error.
#[test]
fn lld_235965_nobits_debug_info_with_undefined_symbol_reports_the_symbol() {
    if !host_has(&["yaml2obj"]) {
        return;
    }
    let t = TestDir::new();
    let object = yaml(
        &t,
        "nobits",
        &format!(
            "{HEADER}Sections:\n  - Name: .text\n    Type: SHT_PROGBITS\n    Flags: [ SHF_ALLOC, SHF_EXECINSTR ]\n    \
             Content: E800000000\n  - Name: .rela.text\n    Type: SHT_RELA\n    Info: .text\n    Relocations:\n      \
             - Offset: 0x1\n        Symbol: foo\n        Type: R_X86_64_PLT32\n        Addend: -4\n  \
             - Name: .debug_info\n    Type: SHT_NOBITS\n    Size: 0x10\nSymbols:\n  - Name: _start\n    \
             Section: .text\n    Binding: STB_GLOBAL\n  - Name: foo\n    Binding: STB_GLOBAL\n"
        ),
    );
    let out = link(&t, &[&object, "-o", "nobits.out"]);
    assert_diagnosed(&out, &["undefined symbol", "foo"]);
}

/// A COMDAT group whose second member is `member`, kept in a `-r` link.
fn group_with_member(member: &str) -> String {
    format!(
        "{HEADER}Sections:\n  - Name: .group\n    Type: SHT_GROUP\n    Link: .symtab\n    Info: sig\n    \
         Members:\n      - SectionOrType: GRP_COMDAT\n      - SectionOrType: {member}\n  - Name: .text.sig\n    \
         Type: SHT_PROGBITS\n    Flags: [ SHF_ALLOC, SHF_EXECINSTR, SHF_GROUP ]\n    Content: C3\nSymbols:\n  \
         - Name: sig\n    Section: .text.sig\n    Binding: STB_GLOBAL\n"
    )
}

/// LLD #243369: a kept SHT_GROUP whose member is section 0 or an index past
/// the section table made `ld.lld -r` dereference null or read past the
/// section array. It must be rejected like a bad index in a discarded group.
#[test]
fn lld_243369_kept_group_with_invalid_member_is_rejected() {
    if !host_has(&["yaml2obj"]) {
        return;
    }
    let t = TestDir::new();
    let valid = yaml(&t, "valid", &group_with_member(".text.sig"));
    link_ok(&t, &["-r", &valid, "-o", "valid.out.o"]);
    for (name, member) in [("zero", "0"), ("past", "10")] {
        let object = yaml(&t, name, &group_with_member(member));
        let out = link(&t, &["-r", &object, "-o", "out.o"]);
        assert_diagnosed(&out, &[&object]);
    }
}

/// LLD #243372: `ch_addralign` of an SHF_COMPRESSED section was not checked
/// for a power of two: an assertion, or an output with `sh_addralign` 3.
#[test]
fn lld_243372_compressed_section_alignment_must_be_a_power_of_two() {
    if !host_has(&["yaml2obj"]) {
        return;
    }
    let t = TestDir::new();
    let section = |align: &str| {
        format!(
            "{HEADER}Sections:\n  - Name: .debug_x\n    Type: SHT_PROGBITS\n    Flags: [ SHF_COMPRESSED ]\n    \
             AddressAlign: 0x8\n    Content: 01000000000000000100000000000000{align}00000000000000789C8B000000590059\n"
        )
    };
    let good = yaml(&t, "good", &section("01"));
    link_ok(&t, &["-r", &good, "-o", "good.out.o"]);
    let bad = yaml(&t, "chdr", &section("03"));
    for args in [&["-r", &bad, "-o", "out.o"][..], &[&bad, "-o", "out"][..]] {
        let out = link(&t, args);
        assert_diagnosed(&out, &[&bad, ".debug_x"]);
    }
}

/// LLD #243642: relocation sections were read from `sh_offset` without
/// checking them against the file, so a `.rela.text` at or past the end of
/// the input read past the buffer (or segfaulted).
#[test]
fn lld_243642_relocation_section_past_the_file_is_rejected() {
    if !host_has(&["yaml2obj"]) {
        return;
    }
    let t = TestDir::new();
    let object = |name: &str, offset: Option<&str>| {
        let offset = offset.map(|o| format!("    ShOffset: {o}\n")).unwrap_or_default();
        yaml(
            &t,
            name,
            &format!(
                "{HEADER}Sections:\n  - Name: .text\n    Type: SHT_PROGBITS\n    Flags: [ SHF_ALLOC, SHF_EXECINSTR ]\n    \
                 AddressAlign: 0x4\n    Content: E800000000C3C3\n  - Name: .rela.text\n    Type: SHT_RELA\n    \
                 Flags: [ SHF_INFO_LINK ]\n    Link: .symtab\n    AddressAlign: 0x8\n    Info: .text\n{offset}    \
                 Relocations:\n      - Offset: 0x1\n        Symbol: foo\n        Type: R_X86_64_PLT32\n        \
                 Addend: -4\nSymbols:\n  - Name: _start\n    Section: .text\n    Binding: STB_GLOBAL\n  \
                 - Name: foo\n    Section: .text\n    Binding: STB_GLOBAL\n    Value: 0x6\n"
            ),
        )
    };
    let valid = object("valid", None);
    link_ok(&t, &[&valid, "-o", "valid.out"]);
    let size = std::fs::metadata(t.path(&valid)).unwrap().len().to_string();
    for (name, offset) in [("at_end", size.as_str()), ("far", "0x100000000")] {
        let bad = object(name, Some(offset));
        let out = link(&t, &[&bad, "-o", "rela.out"]);
        assert_diagnosed(&out, &[&bad]);
    }
}

/// LLD #211500: `ld.lld -r` rejected a writable SHF_MERGE section
/// (`.data..ro_after_init`, flags WAM, entsize 8) that clang can emit with
/// `--save-temps=obj`; GNU ld accepts it.
#[test]
#[ignore = "Bald shares LLD #211500: ld.lld -r rejects a writable SHF_MERGE section"]
fn lld_211500_relocatable_link_accepts_writable_merge_section() {
    if !host_has(&["yaml2obj", "readelf"]) {
        return;
    }
    let t = TestDir::new();
    let object = yaml(
        &t,
        "mmu",
        &format!(
            "{HEADER}Sections:\n  - Name: .data..ro_after_init\n    Type: SHT_PROGBITS\n    \
             Flags: [ SHF_WRITE, SHF_ALLOC, SHF_MERGE ]\n    AddressAlign: 8\n    EntSize: 8\n    \
             Content: '0100000000000000'\n"
        ),
    );
    link_ok(&t, &["-r", &object, "-o", "vmlinux.o"]);
    assert!(readelf(&t, &["-SW"], "vmlinux.o").contains(".data..ro_after_init"));
}
