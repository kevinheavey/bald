//! Malformed or unusual COFF objects that crash lld-link: Bald must either
//! link them or refuse them with a diagnostic, never crash.

use crate::{assert_no_crash, assert_rejected, bald_link, coff_tools, patch, yaml_object};
use bald_test_support_pe::pe::{P, run};
use std::process::Command;

const HEADER: &str = "--- !COFF
header:
  Machine:         IMAGE_FILE_MACHINE_AMD64
  Characteristics: [ ]
";

/// The first section header of a yaml2obj object without an optional header.
const SECTION: usize = 20;

fn dll_args(t: &P, name: &str, object: &std::path::Path) -> Vec<String> {
    vec![
        "/dll".into(),
        "/noentry".into(),
        "/machine:x64".into(),
        format!("/out:{}", t.path(&format!("{name}.dll")).display()),
        object.display().to_string(),
    ]
}

fn link_dll(t: &P, name: &str, object: &std::path::Path, extra: &[&str]) -> std::process::Output {
    let args = dll_args(t, name, object);
    let mut all: Vec<&str> = args.iter().map(String::as_str).collect();
    all.extend_from_slice(extra);
    bald_link(t, &all)
}

fn text_f(data: &str, relocations: &str) -> String {
    format!(
        "{HEADER}sections:
  - Name:            .text
    Characteristics: [ IMAGE_SCN_CNT_CODE, IMAGE_SCN_MEM_EXECUTE, IMAGE_SCN_MEM_READ ]
    Alignment:       16
    SectionData:     {data}
{relocations}symbols:
  - Name:            f
    Value:           0
    SectionNumber:   1
    SimpleType:      IMAGE_SYM_TYPE_NULL
    ComplexType:     IMAGE_SYM_DTYPE_FUNCTION
    StorageClass:    IMAGE_SYM_CLASS_EXTERNAL
"
    )
}

const CALL_G: &str = "    Relocations:
      - VirtualAddress:  1
        SymbolName:      g
        Type:            IMAGE_REL_AMD64_REL32
";

const G_SYMBOL: &str = "  - Name:            g
    Value:           5
    SectionNumber:   1
    SimpleType:      IMAGE_SYM_TYPE_NULL
    ComplexType:     IMAGE_SYM_DTYPE_FUNCTION
    StorageClass:    IMAGE_SYM_CLASS_EXTERNAL
";

/// LLD #235243: lld-link crashes in fixTlsAlignment when `_tls_used` is
/// absolute or lives in a section that is not output (IMAGE_SCN_LNK_INFO).
#[test]
fn lld_235243_tls_used_without_an_output_section_does_not_crash() {
    if !coff_tools() {
        return;
    }
    let t = P::new();
    let source = t.path("abs.s");
    std::fs::write(
        &source,
        ".text\n.globl main\nmain:\n  ret\n.section .tls$,\"dw\"\n.p2align 4\n.quad 0\n.globl _tls_used\n_tls_used = 0x1000\n",
    )
    .unwrap();
    let absolute = t.path("abs.obj");
    run(Command::new("llvm-mc")
        .args(["-filetype=obj", "-triple=x86_64-windows-msvc", "-o"])
        .arg(&absolute)
        .arg(&source));
    let info = yaml_object(
        &t,
        "info",
        &format!(
            "{HEADER}sections:
  - Name:            .text
    Characteristics: [ IMAGE_SCN_CNT_CODE, IMAGE_SCN_MEM_EXECUTE, IMAGE_SCN_MEM_READ ]
    Alignment:       4
    SectionData:     C3
  - Name:            '.tls$'
    Characteristics: [ IMAGE_SCN_CNT_INITIALIZED_DATA, IMAGE_SCN_MEM_READ, IMAGE_SCN_MEM_WRITE ]
    Alignment:       16
    SectionData:     '0000000000000000'
  - Name:            .rdata
    Characteristics: [ IMAGE_SCN_CNT_INITIALIZED_DATA, IMAGE_SCN_MEM_READ, IMAGE_SCN_LNK_INFO ]
    Alignment:       8
    SectionData:     '{}'
symbols:
  - Name:            main
    Value:           0
    SectionNumber:   1
    SimpleType:      IMAGE_SYM_TYPE_NULL
    ComplexType:     IMAGE_SYM_DTYPE_NULL
    StorageClass:    IMAGE_SYM_CLASS_EXTERNAL
  - Name:            _tls_used
    Value:           0
    SectionNumber:   3
    SimpleType:      IMAGE_SYM_TYPE_NULL
    ComplexType:     IMAGE_SYM_DTYPE_NULL
    StorageClass:    IMAGE_SYM_CLASS_EXTERNAL
",
            "00".repeat(40)
        ),
    );
    for (name, object) in [("abs", &absolute), ("info", &info)] {
        let output = bald_link(
            &t,
            &[
                "/entry:main",
                "/subsystem:console",
                &format!("/out:{}", t.path(&format!("{name}.exe")).display()),
                &object.display().to_string(),
            ],
        );
        assert_no_crash(&output, name);
    }
}

/// LLD #235244: a weak external whose auxiliary TagIndex is past the end of
/// the symbol table is used unchecked, and lld-link crashes instead of
/// reporting the malformed object.
#[test]
fn lld_235244_out_of_range_weak_external_tag_index_is_rejected() {
    if !coff_tools() {
        return;
    }
    let t = P::new();
    for index in [3u64, 1000, 0xffff_ffff] {
        let object = yaml_object(
            &t,
            &format!("weak{index}"),
            &format!(
                "{HEADER}sections:
  - Name:            .text
    Characteristics: [ IMAGE_SCN_CNT_CODE, IMAGE_SCN_MEM_EXECUTE, IMAGE_SCN_MEM_READ ]
    Alignment:       16
    SectionData:     C3
symbols:
  - Name:            main
    Value:           0
    SectionNumber:   1
    SimpleType:      IMAGE_SYM_TYPE_NULL
    ComplexType:     IMAGE_SYM_DTYPE_FUNCTION
    StorageClass:    IMAGE_SYM_CLASS_EXTERNAL
  - Name:            foo
    Value:           0
    SectionNumber:   0
    SimpleType:      IMAGE_SYM_TYPE_NULL
    ComplexType:     IMAGE_SYM_DTYPE_NULL
    StorageClass:    IMAGE_SYM_CLASS_WEAK_EXTERNAL
    WeakExternal:
      TagIndex:        {index}
      Characteristics: IMAGE_WEAK_EXTERN_SEARCH_ALIAS
"
            ),
        );
        let output = bald_link(
            &t,
            &[
                "/entry:main",
                "/subsystem:console",
                &format!("/out:{}", t.path("weak.exe").display()),
                &object.display().to_string(),
            ],
        );
        assert_rejected(&output, &format!("TagIndex {index}"));
    }
}

fn load_config_object(t: &P, name: &str, characteristics: &str, data: &str, raw_size: &str) -> std::path::PathBuf {
    yaml_object(
        t,
        name,
        &format!(
            "{HEADER}sections:
  - Name:            .rdata
    Characteristics: [ {characteristics} ]
    Alignment:       16
    SectionData:     '{data}'
{raw_size}symbols:
  - Name:            _load_config_used
    Value:           0
    SectionNumber:   1
    SimpleType:      IMAGE_SYM_TYPE_NULL
    ComplexType:     IMAGE_SYM_DTYPE_NULL
    StorageClass:    IMAGE_SYM_CLASS_EXTERNAL
"
        ),
    )
}

/// LLD #235966: lld-link segfaults in prepareLoadConfig when
/// `_load_config_used` is defined in a section that is not output.
#[test]
fn lld_235966_load_config_in_an_info_section_does_not_crash() {
    if !coff_tools() {
        return;
    }
    let t = P::new();
    let body = format!("70{}", "00".repeat(111));
    let object = load_config_object(
        &t,
        "lc",
        "IMAGE_SCN_CNT_INITIALIZED_DATA, IMAGE_SCN_LNK_INFO, IMAGE_SCN_MEM_READ",
        &body,
        "",
    );
    assert_no_crash(&link_dll(&t, "lc", &object, &[]), "load config in a LNK_INFO section");
}

/// LLD #235968: lld-link reads out of bounds in initializeLoadConfig when
/// the section holding `_load_config_used` has a SizeOfRawData but no raw
/// data (PointerToRawData 0).
#[test]
fn lld_235968_load_config_section_without_raw_data_does_not_crash() {
    if !coff_tools() {
        return;
    }
    let t = P::new();
    let object = load_config_object(
        &t,
        "lc",
        "IMAGE_SCN_CNT_INITIALIZED_DATA, IMAGE_SCN_MEM_READ",
        "",
        "    SizeOfRawData:   112\n",
    );
    assert_no_crash(&link_dll(&t, "lc", &object, &[]), "load config without raw data");
}

/// LLD #235970: an associative COMDAT whose parent section number is past
/// the section table makes lld-link read past its chunk vector instead of
/// reporting the malformed object.
#[test]
fn lld_235970_associative_comdat_parent_past_section_table_is_rejected() {
    if !coff_tools() {
        return;
    }
    let t = P::new();
    let object = yaml_object(
        &t,
        "assoc",
        &format!(
            "{HEADER}sections:
  - Name:            .text
    Characteristics: [ IMAGE_SCN_CNT_CODE, IMAGE_SCN_LNK_COMDAT, IMAGE_SCN_MEM_EXECUTE, IMAGE_SCN_MEM_READ ]
    Alignment:       16
    SectionData:     C3
  - Name:            .rdata
    Characteristics: [ IMAGE_SCN_CNT_INITIALIZED_DATA, IMAGE_SCN_LNK_COMDAT, IMAGE_SCN_MEM_READ ]
    Alignment:       4
    SectionData:     '00000000'
symbols:
  - Name:            .text
    Value:           0
    SectionNumber:   1
    SimpleType:      IMAGE_SYM_TYPE_NULL
    ComplexType:     IMAGE_SYM_DTYPE_NULL
    StorageClass:    IMAGE_SYM_CLASS_STATIC
    SectionDefinition:
      Length:          1
      NumberOfRelocations: 0
      NumberOfLinenumbers: 0
      CheckSum:        0
      Number:          1
      Selection:       IMAGE_COMDAT_SELECT_ANY
  - Name:            entry
    Value:           0
    SectionNumber:   1
    SimpleType:      IMAGE_SYM_TYPE_NULL
    ComplexType:     IMAGE_SYM_DTYPE_FUNCTION
    StorageClass:    IMAGE_SYM_CLASS_EXTERNAL
  - Name:            .rdata
    Value:           0
    SectionNumber:   2
    SimpleType:      IMAGE_SYM_TYPE_NULL
    ComplexType:     IMAGE_SYM_DTYPE_NULL
    StorageClass:    IMAGE_SYM_CLASS_STATIC
    SectionDefinition:
      Length:          4
      NumberOfRelocations: 0
      NumberOfLinenumbers: 0
      CheckSum:        0
      Number:          3
      Selection:       IMAGE_COMDAT_SELECT_ASSOCIATIVE
"
        ),
    );
    assert_rejected(&link_dll(&t, "assoc", &object, &[]), "associative parent 3 of 2 sections");
}

/// LLD #237343: an undefined external symbol whose string-table name is
/// empty crashes lld-link; it must be reported (it is undefined either way).
#[test]
fn lld_237343_undefined_symbol_with_an_empty_name_is_rejected() {
    if !coff_tools() {
        return;
    }
    let t = P::new();
    let object = yaml_object(
        &t,
        "empty",
        &format!(
            "{HEADER}sections:
  - Name:            .text
    Characteristics: [ IMAGE_SCN_CNT_CODE, IMAGE_SCN_MEM_EXECUTE, IMAGE_SCN_MEM_READ ]
    Alignment:       16
    SectionData:     C3
symbols:
  - Name:            undefined_function
    Value:           0
    SectionNumber:   0
    SimpleType:      IMAGE_SYM_TYPE_NULL
    ComplexType:     IMAGE_SYM_DTYPE_NULL
    StorageClass:    IMAGE_SYM_CLASS_EXTERNAL
"
        ),
    );
    let data = std::fs::read(&object).unwrap();
    let name = data.windows(18).rposition(|window| window == b"undefined_function").unwrap();
    patch(&object, name, b"\0");
    for extra in [&[][..], &["/force:unresolved"]] {
        let output = link_dll(&t, "empty", &object, extra);
        if extra.is_empty() {
            assert_rejected(&output, "empty undefined name");
        } else {
            assert_no_crash(&output, "empty undefined name, /force:unresolved");
        }
    }
}

/// LLD #238930: ICF crashes on a relocation whose SymbolTableIndex names an
/// auxiliary symbol record; the object must be refused instead.
#[test]
fn lld_238930_relocation_naming_an_aux_record_is_rejected() {
    if !coff_tools() {
        return;
    }
    let t = P::new();
    let comdat = |name: &str, relocation: &str| {
        format!(
            "  - Name:            '{name}'
    Characteristics: [ IMAGE_SCN_CNT_CODE, IMAGE_SCN_LNK_COMDAT, IMAGE_SCN_MEM_EXECUTE, IMAGE_SCN_MEM_READ ]
    Alignment:       16
    SectionData:     '0000000000000000'
    Relocations:
      - VirtualAddress:  0
        {relocation}
        Type:            IMAGE_REL_AMD64_ADDR64
"
        )
    };
    let definition = |name: &str, number: u32| {
        format!(
            "  - Name:            '{name}'
    Value:           0
    SectionNumber:   {number}
    SimpleType:      IMAGE_SYM_TYPE_NULL
    ComplexType:     IMAGE_SYM_DTYPE_NULL
    StorageClass:    IMAGE_SYM_CLASS_STATIC
    SectionDefinition:
      Length:          8
      NumberOfRelocations: 1
      NumberOfLinenumbers: 0
      CheckSum:        0
      Number:          {number}
      Selection:       IMAGE_COMDAT_SELECT_NODUPLICATES
"
        )
    };
    let external = |name: &str, section: i32, kind: &str| {
        format!(
            "  - Name:            {name}
    Value:           0
    SectionNumber:   {section}
    SimpleType:      IMAGE_SYM_TYPE_NULL
    ComplexType:     {kind}
    StorageClass:    IMAGE_SYM_CLASS_EXTERNAL
"
        )
    };
    let yaml = format!(
        "{HEADER}sections:\n{}{}symbols:\n{}{}{}{}{}",
        comdat(".text$a", "SymbolTableIndex: 1"),
        comdat(".text$b", "SymbolName:      abs"),
        definition(".text$a", 1),
        definition(".text$b", 2),
        external("f1", 1, "IMAGE_SYM_DTYPE_FUNCTION"),
        external("f2", 2, "IMAGE_SYM_DTYPE_FUNCTION"),
        external("abs", -1, "IMAGE_SYM_DTYPE_NULL"),
    );
    let object = yaml_object(&t, "icf", &yaml);
    for extra in [&["/opt:icf"][..], &["/opt:noicf"]] {
        let mut flags = vec!["/export:f1", "/export:f2"];
        flags.extend_from_slice(extra);
        let output = link_dll(&t, "icf", &object, &flags);
        assert_rejected(&output, &format!("relocation to an aux record {extra:?}"));
    }
}

/// LLD #239191: a COMDAT section that also has IMAGE_SCN_LNK_REMOVE leaves a
/// leader without a chunk, and lld-link segfaults on it later.
#[test]
fn lld_239191_comdat_section_with_lnk_remove_does_not_crash() {
    if !coff_tools() {
        return;
    }
    let t = P::new();
    let object = yaml_object(
        &t,
        "remove",
        &format!(
            "{HEADER}sections:
  - Name:            .text
    Characteristics: [ IMAGE_SCN_CNT_CODE, IMAGE_SCN_LNK_REMOVE, IMAGE_SCN_LNK_COMDAT, IMAGE_SCN_MEM_EXECUTE, IMAGE_SCN_MEM_READ ]
    Alignment:       4
    SectionData:     '00000000'
    Relocations:
      - VirtualAddress:  0
        SymbolName:      __imp_f
        Type:            IMAGE_REL_AMD64_ADDR32NB
symbols:
  - Name:            .text
    Value:           0
    SectionNumber:   1
    SimpleType:      IMAGE_SYM_TYPE_NULL
    ComplexType:     IMAGE_SYM_DTYPE_NULL
    StorageClass:    IMAGE_SYM_CLASS_STATIC
    SectionDefinition:
      Length:          4
      NumberOfRelocations: 1
      NumberOfLinenumbers: 0
      CheckSum:        0
      Number:          0
      Selection:       IMAGE_COMDAT_SELECT_ANY
  - Name:            f
    Value:           0
    SectionNumber:   1
    SimpleType:      IMAGE_SYM_TYPE_NULL
    ComplexType:     IMAGE_SYM_DTYPE_FUNCTION
    StorageClass:    IMAGE_SYM_CLASS_EXTERNAL
  - Name:            __imp_f
    Value:           0
    SectionNumber:   0
    SimpleType:      IMAGE_SYM_TYPE_NULL
    ComplexType:     IMAGE_SYM_DTYPE_FUNCTION
    StorageClass:    IMAGE_SYM_CLASS_EXTERNAL
"
        ),
    );
    for extra in [&[][..], &["/opt:noref"]] {
        assert_no_crash(&link_dll(&t, "remove", &object, extra), &format!("COMDAT + LNK_REMOVE {extra:?}"));
    }
}

/// LLD #239205: a section whose relocation table runs past the end of the
/// file makes lld-link iterate a null relocation array and crash.
#[test]
fn lld_239205_relocation_table_past_end_of_file_is_rejected() {
    if !coff_tools() {
        return;
    }
    let t = P::new();
    let object = yaml_object(&t, "relocs", &(text_f("E800000000C3", CALL_G) + G_SYMBOL));
    assert_no_crash(&link_dll(&t, "relocs", &object, &[]), "intact object");
    for count in [90u16, 0xffff] {
        patch(&object, SECTION + 32, &count.to_le_bytes());
        for extra in [&[][..], &["/opt:noref"]] {
            let output = link_dll(&t, "relocs", &object, extra);
            assert_rejected(&output, &format!("{count} relocations {extra:?}"));
        }
    }
}

/// LLD #239370: a relocation SymbolTableIndex not below the number of
/// symbols (past the table, or with the table itself out of the file) is
/// used unchecked and crashes lld-link.
#[test]
fn lld_239370_relocation_symbol_index_past_symbol_table_is_rejected() {
    if !coff_tools() {
        return;
    }
    let t = P::new();
    let reloc = |index: u32| {
        format!(
            "    Relocations:
      - VirtualAddress:  1
        SymbolTableIndex: {index}
        Type:            IMAGE_REL_AMD64_REL32
"
        )
    };
    let past = yaml_object(&t, "symidx", &(text_f("E800000000C3", &reloc(2)) + G_SYMBOL));
    assert_rejected(&link_dll(&t, "symidx", &past, &[]), "SymbolTableIndex 2 of 2 symbols");
    let moved = yaml_object(&t, "nosymtab", &(text_f("E800000000C3", &reloc(1)) + G_SYMBOL));
    assert_no_crash(&link_dll(&t, "nosymtab", &moved, &[]), "intact object");
    patch(&moved, 8, &[0xff]);
    assert_rejected(&link_dll(&t, "nosymtab", &moved, &[]), "symbol table past the end of the file");
}

/// LLD #239406: a section whose raw data extends past the end of the file
/// reaches cantFail (release builds silently write zeros); it must be
/// diagnosed.
#[test]
fn lld_239406_section_data_past_end_of_file_is_rejected() {
    if !coff_tools() {
        return;
    }
    let t = P::new();
    let object = yaml_object(&t, "size", &text_f("C3", ""));
    let length = std::fs::read(&object).unwrap().len() as u32;
    let raw = u32::from_le_bytes(std::fs::read(&object).unwrap()[SECTION + 20..SECTION + 24].try_into().unwrap());
    patch(&object, SECTION + 16, &(length - raw).to_le_bytes());
    assert_no_crash(&link_dll(&t, "size", &object, &[]), "section data ending at EOF");
    patch(&object, SECTION + 16, &4097u32.to_le_bytes());
    assert_rejected(&link_dll(&t, "size", &object, &[]), "section data past EOF");
}

/// LLD #239490: the reserved section alignment code 0xF makes lld-link
/// assert (and release builds accept a 16 KiB alignment silently).
#[test]
fn lld_239490_reserved_alignment_code_does_not_crash() {
    if !coff_tools() {
        return;
    }
    let t = P::new();
    let object = yaml_object(&t, "align", &text_f("C3", "").replace("Alignment:       16", "Alignment:       8192"));
    patch(&object, SECTION + 38, &[0xf0]);
    assert_no_crash(&link_dll(&t, "align", &object, &[]), "alignment code 0xF");
}

/// LLD #239491: a truncated S_OBJNAME or S_COMPILE3 record in `.debug$S`
/// reaches cantFail in ObjFile::initializeFlags; it must be ignored or
/// diagnosed.
#[test]
fn lld_239491_truncated_objname_and_compile3_records_do_not_crash() {
    if !coff_tools() {
        return;
    }
    let t = P::new();
    for kind in ["0111", "3C11"] {
        let yaml = format!(
            "{HEADER}sections:
  - Name:            .text
    Characteristics: [ IMAGE_SCN_CNT_CODE, IMAGE_SCN_MEM_EXECUTE, IMAGE_SCN_MEM_READ ]
    Alignment:       16
    SectionData:     C3
  - Name:            '.debug$S'
    Characteristics: [ IMAGE_SCN_CNT_INITIALIZED_DATA, IMAGE_SCN_MEM_DISCARDABLE, IMAGE_SCN_MEM_READ ]
    Alignment:       4
    SectionData:     '04000000F1000000040000000200{kind}'
symbols:
  - Name:            f
    Value:           0
    SectionNumber:   1
    SimpleType:      IMAGE_SYM_TYPE_NULL
    ComplexType:     IMAGE_SYM_DTYPE_FUNCTION
    StorageClass:    IMAGE_SYM_CLASS_EXTERNAL
"
        );
        let object = yaml_object(&t, &format!("rec{kind}"), &yaml);
        for extra in [&[][..], &["/debug"]] {
            let output = link_dll(&t, &format!("rec{kind}"), &object, extra);
            assert_no_crash(&output, &format!("truncated record {kind} {extra:?}"));
        }
    }
}

/// LLD #239529: duplicate FileChecksums subsections in `.debug$S` make
/// lld-link assert while printing the source location of an undefined
/// symbol; the ordinary undefined-symbol error must come out.
#[test]
fn lld_239529_duplicate_codeview_subsections_still_report_the_undefined_symbol() {
    if !coff_tools() {
        return;
    }
    let t = P::new();
    let checksums = "      - !FileChecksums
        Checksums:
          - FileName:        'a.c'
            Kind:            None
            Checksum:        ''
";
    let yaml = format!(
        "{HEADER}sections:
  - Name:            .text
    Characteristics: [ IMAGE_SCN_CNT_CODE, IMAGE_SCN_MEM_EXECUTE, IMAGE_SCN_MEM_READ ]
    Alignment:       16
    SectionData:     E800000000C3
{CALL_G}  - Name:            '.debug$S'
    Characteristics: [ IMAGE_SCN_CNT_INITIALIZED_DATA, IMAGE_SCN_MEM_DISCARDABLE, IMAGE_SCN_MEM_READ ]
    Alignment:       4
    Subsections:
      - !Lines
        CodeSize:        6
        Flags:           [ ]
        RelocOffset:     0
        RelocSegment:    0
        Blocks:
          - FileName:        'a.c'
            Lines:
              - Offset:          0
                LineStart:       1
                IsStatement:     false
                EndDelta:        0
            Columns:         []
{checksums}{checksums}      - !StringTable
        Strings:
          - 'a.c'
    Relocations:
      - VirtualAddress:  12
        SymbolName:      f
        Type:            IMAGE_REL_AMD64_SECREL
symbols:
  - Name:            f
    Value:           0
    SectionNumber:   1
    SimpleType:      IMAGE_SYM_TYPE_NULL
    ComplexType:     IMAGE_SYM_DTYPE_FUNCTION
    StorageClass:    IMAGE_SYM_CLASS_EXTERNAL
  - Name:            g
    Value:           0
    SectionNumber:   0
    SimpleType:      IMAGE_SYM_TYPE_NULL
    ComplexType:     IMAGE_SYM_DTYPE_FUNCTION
    StorageClass:    IMAGE_SYM_CLASS_EXTERNAL
"
    );
    let object = yaml_object(&t, "dupcks", &yaml);
    let output = link_dll(&t, "dupcks", &object, &["/export:f"]);
    assert_rejected(&output, "duplicate FileChecksums");
    let text = bald_test_support_pe::pe::stderr(&output);
    assert!(text.contains("undefined") && text.contains('g'), "{text}");
}

/// LLD #239537: an empty section declaration (IMAGE_SYM_CLASS_SECTION,
/// section 0) whose inline name starts with `/` leaves an unchecked
/// "invalid section name" error and aborts lld-link.
#[test]
fn lld_239537_section_declaration_named_with_a_slash_does_not_crash() {
    if !coff_tools() {
        return;
    }
    let t = P::new();
    let yaml = text_f("C3", "")
        + "  - Name:            '/idata$4'
    Value:           0
    SectionNumber:   0
    SimpleType:      IMAGE_SYM_TYPE_NULL
    ComplexType:     IMAGE_SYM_DTYPE_NULL
    StorageClass:    IMAGE_SYM_CLASS_SECTION
";
    let object = yaml_object(&t, "secdecl", &yaml);
    assert_no_crash(&link_dll(&t, "secdecl", &object, &[]), "section declaration /idata$4");
}

/// LLD #239540: an IMAGE_FILE_MACHINE_UNKNOWN object with a relocation
/// reaches llvm_unreachable("unknown machine type") in lld-link.
#[test]
fn lld_239540_relocation_in_a_machine_unknown_object_does_not_crash() {
    if !coff_tools() {
        return;
    }
    let t = P::new();
    let yaml = (text_f("E800000000C3", "") + G_SYMBOL)
        .replace("IMAGE_FILE_MACHINE_AMD64", "IMAGE_FILE_MACHINE_UNKNOWN")
        .replace(
            "    SectionData:     E800000000C3\n",
            "    SectionData:     E800000000C3
    Relocations:
      - VirtualAddress:  1
        SymbolName:      g
        Type:            20
",
        );
    let object = yaml_object(&t, "unk", &yaml);
    let out = format!("/out:{}", t.path("unk.dll").display());
    let input = object.display().to_string();
    for flags in [&["/machine:x64"][..], &["/machine:x64", "/fixed"], &["/machine:x86"], &[]] {
        let mut args = vec!["/dll", "/noentry", &out, &input];
        args.extend_from_slice(flags);
        assert_no_crash(&bald_link(&t, &args), &format!("machine-unknown relocation {flags:?}"));
    }
}

/// LLD #243352: a NumberOfSymbols increased by 2^31 wraps the string table
/// check, and lld-link walks two billion symbols past the buffer; the
/// object must be rejected.
#[test]
fn lld_243352_symbol_count_past_end_of_file_is_rejected() {
    if !coff_tools() {
        return;
    }
    let t = P::new();
    let object = yaml_object(&t, "nsyms", &text_f("C3", ""));
    assert_no_crash(&link_dll(&t, "nsyms", &object, &[]), "intact object");
    patch(&object, 15, &[0x80]);
    assert_rejected(&link_dll(&t, "nsyms", &object, &[]), "NumberOfSymbols 0x80000001");
}
