//! Malformed or unusual objects that crash ld64.lld or make it read past its
//! input. Bald must reject them with a diagnostic (or link them correctly),
//! never crash, hang or copy bytes from outside the input.

use crate::{Lab, objdump};
use bald_test_support_macho::lld_pairs::Image;
use std::path::Path;

struct Object {
    cpu: u32,
    subtype: u8,
    content: &'static str,
    address: u8,
    relocation: u8,
    reloff: u32,
}

/// The arm64 object from the LLD reports: `_entry_00000000` in a 9-byte
/// `__text` whose one relocation (type `ARM64_RELOC_ADDEND`, 10) names the
/// undefined `_target_00000000`. Tests edit it with [`edit`].
const ARM64: Object =
    Object { cpu: 0x100000C, subtype: 0, content: "00000094C0035FD600", address: 0, relocation: 10, reloff: 0xE0 };

/// The x86-64 counterpart: a 7-byte `__text` with `call _target_00000000`
/// (`X86_64_RELOC_BRANCH`).
const X86_64: Object =
    Object { cpu: 0x1000007, subtype: 3, content: "E800000000C300", address: 1, relocation: 2, reloff: 0xD8 };

/// Make the relocation in [`ARM64`] an `ARM64_RELOC_BRANCH26`, which links.
const BRANCH26: (&str, &str) = ("type:            10", "type:            2");

/// Render the single-section object, then apply each field edit once in order.
fn edit(base: Object, edits: &[(&str, &str)]) -> String {
    let Object { cpu, subtype, content, address, relocation, reloff } = base;
    let size = content.len() / 2;
    let symoff = reloff + 8; // One relocation.
    let stroff = symoff + 2 * 16; // Two nlist_64 entries.
    let mut text = format!(
        "--- !mach-o
IsLittleEndian:  true
FileHeader:
  magic:           0xFEEDFACF
  cputype:         0x{cpu:X}
  cpusubtype:      0x{subtype:X}
  filetype:        0x1
  ncmds:           2
  sizeofcmds:      176
  flags:           0x0
  reserved:        0x0
LoadCommands:
  - cmd:             LC_SEGMENT_64
    cmdsize:         152
    segname:         ''
    vmaddr:          0
    vmsize:          {size}
    fileoff:         208
    filesize:        {size}
    maxprot:         7
    initprot:        7
    nsects:          1
    flags:           0
    Sections:
      - sectname:        __text
        segname:         __TEXT
        addr:            0x0
        size:            {size}
        offset:          0xD0
        align:           2
        reloff:          0x{reloff:X}
        nreloc:          1
        flags:           0x80000400
        reserved1:       0x0
        reserved2:       0x0
        reserved3:       0x0
        content:         {content}
        relocations:
          - address:         0x{address:X}
            symbolnum:       1
            pcrel:           true
            length:          2
            extern:          true
            type:            {relocation}
            scattered:       false
            value:           0
  - cmd:             LC_SYMTAB
    cmdsize:         24
    symoff:          {symoff}
    nsyms:           2
    stroff:          {stroff}
    strsize:         34
LinkEditData:
  NameList:
    - n_strx:          1
      n_type:          0xF
      n_sect:          1
      n_desc:          0
      n_value:         0
    - n_strx:          17
      n_type:          0x1
      n_sect:          0
      n_desc:          0
      n_value:         0
  StringTable:
    - ''
    - _entry_00000000
    - _target_00000000
...
"
    );
    for &(from, to) in edits {
        let at = text.find(from).unwrap_or_else(|| panic!("{from:?} is not in the YAML"));
        text.replace_range(at..at + from.len(), to);
    }
    text
}

/// `object` with `bytes` written at `offset`, saved as `name`.
fn patched(lab: &Lab, object: &Path, name: &str, offset: usize, bytes: &[u8]) -> std::path::PathBuf {
    let mut data = std::fs::read(object).unwrap();
    data[offset..offset + bytes.len()].copy_from_slice(bytes);
    lab.write(name, data)
}

fn dylib_flags() -> [&'static str; 3] {
    ["-dylib", "-undefined", "dynamic_lookup"]
}

/// Link `object` as a dylib, which must fail with an error; its stderr.
fn rejects(lab: &Lab, arch: &str, object: &Path) -> String {
    let out = lab.link(arch, "out.dylib", &[object], &dylib_flags());
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    assert!(!out.status.success(), "{} linked:\n{stderr}", object.display());
    assert!(stderr.contains("error"), "{}: no error reported:\n{stderr}", object.display());
    stderr
}

/// The untouched inputs link, so the rejections below are down to the edits.
fn controls_link(lab: &Lab) {
    let arm64 = lab.yaml("control-arm64.o", &edit(ARM64, &[BRANCH26]));
    lab.link_ok("arm64", "control-arm64.dylib", &[&arm64], &dylib_flags());
    let x86_64 = lab.yaml("control-x86_64.o", &edit(X86_64, &[]));
    lab.link_ok("x86_64", "control-x86_64.dylib", &[&x86_64], &dylib_flags());
}

/// LLD #243295: an `ARM64_RELOC_ADDEND` or `ARM64_RELOC_SUBTRACTOR` that is
/// the last relocation of its section has no paired record; ld64.lld reads
/// past the relocation table instead of reporting it.
#[test]
fn lld_243295_unpaired_addend_or_subtractor_is_an_error() {
    let Some(lab) = Lab::new() else { return };
    controls_link(&lab);
    let addend = lab.yaml("addend.o", &edit(ARM64, &[]));
    rejects(&lab, "arm64", &addend);
    let subtractor = lab.yaml(
        "subtractor.o",
        &edit(
            ARM64,
            &[
                ("pcrel:           true", "pcrel:           false"),
                ("length:          2", "length:          3"),
                ("type:            10", "type:            1"),
            ],
        ),
    );
    rejects(&lab, "arm64", &subtractor);
}

/// LLD #243298: an arm64 relocation with an out-of-range type (14) makes
/// ld64.lld assert instead of reporting an invalid relocation. Bald must
/// reject it with a diagnostic about the relocation.
#[test]
fn lld_243298_unknown_arm64_relocation_type_is_reported() {
    let Some(lab) = Lab::new() else { return };
    controls_link(&lab);
    let object = lab.yaml("type14.o", &edit(ARM64, &[("type:            10", "type:            14")]));
    let stderr = rejects(&lab, "arm64", &object);
    assert!(stderr.to_lowercase().contains("reloc"), "the diagnostic does not name the relocation:\n{stderr}");
}

/// LLD #243298: the x86-64 form, a relocation of type 10.
#[test]
fn lld_243298_unknown_x86_64_relocation_type_is_reported() {
    let Some(lab) = Lab::new() else { return };
    controls_link(&lab);
    let object = lab.yaml("type10.o", &edit(X86_64, &[("type:            2", "type:            10")]));
    let stderr = rejects(&lab, "x86_64", &object);
    assert!(stderr.to_lowercase().contains("reloc"), "the diagnostic does not name the relocation:\n{stderr}");
}

/// LLD #243302: a symbol with a reserved `n_type` (basic type 6, as `0x07`
/// or `0x17`) reaches `llvm_unreachable` in ld64.lld. It should be an error
/// naming the symbol.
#[test]
fn lld_243302_reserved_symbol_type_is_an_error() {
    let Some(lab) = Lab::new() else { return };
    controls_link(&lab);
    for n_type in ["0x7", "0x17"] {
        let replacement = format!("n_type:          {n_type}");
        let object =
            lab.yaml(&format!("ntype{n_type}.o"), &edit(ARM64, &[BRANCH26, ("n_type:          0x1", &replacement)]));
        let stderr = rejects(&lab, "arm64", &object);
        assert!(
            stderr.contains("_target_00000000"),
            "n_type {n_type}: the diagnostic does not name the symbol:\n{stderr}"
        );
    }
}

/// LLD #243305: a defined symbol with `N_ARM_THUMB_DEF` in its `n_desc` in a
/// 64-bit object trips an assertion in ld64.lld. Ignoring the flag or
/// rejecting the object are both fine; crashing is not.
#[test]
fn lld_243305_thumb_def_flag_in_64_bit_object_does_not_crash() {
    let Some(lab) = Lab::new() else { return };
    controls_link(&lab);
    let object = lab.yaml("thumb.o", &edit(ARM64, &[BRANCH26, ("n_desc:          0", "n_desc:          8")]));
    let out = lab.link("arm64", "thumb.dylib", &[&object], &dylib_flags());
    let stderr = String::from_utf8_lossy(&out.stderr);
    if out.status.success() {
        let image = Image::read(&lab.path("thumb.dylib"));
        assert!(image.has("_entry_00000000"), "the defined symbol is missing");
    } else {
        assert!(stderr.contains("error"), "failed without an error:\n{stderr}");
    }
}

/// LLD #243309: an external relocation whose `r_symbolnum` is past the
/// symbol table (or with no `LC_SYMTAB` at all) is used unchecked to index
/// the symbol table.
#[test]
fn lld_243309_relocation_symbol_index_out_of_range_is_an_error() {
    let Some(lab) = Lab::new() else { return };
    controls_link(&lab);
    let past = lab.yaml("symnum.o", &edit(ARM64, &[BRANCH26, ("symbolnum:       1", "symbolnum:       2")]));
    rejects(&lab, "arm64", &past);
    // No LC_SYMTAB: the relocation names symbol 1 of an empty table.
    let mut text = edit(
        ARM64,
        &[BRANCH26, ("ncmds:           2", "ncmds:           1"), ("sizeofcmds:      176", "sizeofcmds:      152")],
    );
    text.truncate(text.find("  - cmd:             LC_SYMTAB").unwrap());
    text.push_str("...\n");
    let no_symtab = lab.yaml("nosymtab.o", &text);
    rejects(&lab, "arm64", &no_symtab);
}

/// LLD #243328: ld64.lld walks `ncmds` load commands without checking them
/// against `sizeofcmds` or the file, so too many commands, or a bad
/// `cmdsize`, make it read past the input.
#[test]
fn lld_243328_load_commands_past_sizeofcmds_are_an_error() {
    let Some(lab) = Lab::new() else { return };
    controls_link(&lab);
    let ncmds = lab.yaml("ncmds.o", &edit(X86_64, &[("ncmds:           2", "ncmds:           235")]));
    rejects(&lab, "x86_64", &ncmds);
    // The first command's cmdsize (offset 32 + 4) becomes 93.
    let control = lab.path("control-x86_64.o");
    let cmdsize = patched(&lab, &control, "cmdsize.o", 36, &93u32.to_le_bytes());
    rejects(&lab, "x86_64", &cmdsize);
}

/// LLD #243558: a relocation whose `r_address` is past the end of its
/// section is applied there anyway: ld64.lld segfaults, or writes bytes
/// after the section.
#[test]
fn lld_243558_relocation_offset_past_section_is_an_error() {
    let Some(lab) = Lab::new() else { return };
    controls_link(&lab);
    for address in ["0x40000000", "0x8"] {
        let replacement = format!("address:         {address}");
        let object =
            lab.yaml(&format!("raddr{address}.o"), &edit(ARM64, &[BRANCH26, ("address:         0x0", &replacement)]));
        rejects(&lab, "arm64", &object);
    }
}

/// LLD #243560: a common symbol larger than 2^31 bytes with byte alignment
/// gets alignment `PowerOf2Ceil(size)` truncated to 0 in ld64.lld, which
/// asserts or writes a garbage file. It is valid input and should link
/// with a real alignment.
#[test]
fn lld_243560_huge_common_symbol_gets_a_real_alignment() {
    let Some(lab) = Lab::new() else { return };
    for arch in ["x86_64", "arm64"] {
        let object = lab.asm(&format!("{arch}-apple-macosx11.0"), &format!("big-{arch}"), ".comm _c, 0x80010000, 0\n");
        let out = format!("big-{arch}.dylib");
        let path = lab.link_ok(arch, &out, &[&object], &["-dylib", "-no_uuid"]);
        let image = Image::read(&path);
        let common = image.section("__DATA", "__common").expect("no __DATA,__common");
        assert!(common.size >= 0x8001_0000, "{arch}: __common is {:#x} bytes", common.size);
        assert_eq!(image.value("_c"), common.address, "{arch}: _c is not at the start of __common");
        let headers = objdump(&["--private-headers"], &path);
        let section = headers.split("sectname __common").nth(1).unwrap();
        let align = section.lines().find(|l| l.trim_start().starts_with("align")).unwrap();
        assert!(align.contains("2^") && !align.contains("2^0 "), "{arch}: __common {align}");
        // The same link again gives the same bytes: nothing uninitialised.
        let first = std::fs::read(&path).unwrap();
        std::fs::remove_file(&path).unwrap();
        lab.link_ok(arch, &out, &[&object], &["-dylib", "-no_uuid"]);
        assert!(first == std::fs::read(&path).unwrap(), "{arch}: two links differ");
    }
}

/// LLD #243565: a section's `reloff`/`nreloc` are not checked against the
/// file, so a relocation table past the end of the input is read anyway.
#[test]
fn lld_243565_relocation_table_past_file_is_an_error() {
    let Some(lab) = Lab::new() else { return };
    controls_link(&lab);
    // __text's reloff (file offset 160): 0xE0 -> 0x100000, past the end.
    let control = lab.path("control-arm64.o");
    let reloff = patched(&lab, &control, "reloff.o", 160, &0x10_0000u32.to_le_bytes());
    rejects(&lab, "arm64", &reloff);
    let nreloc = lab.yaml("nreloc.o", &edit(ARM64, &[BRANCH26, ("nreloc:          1", "nreloc:          10")]));
    rejects(&lab, "arm64", &nreloc);
}

/// LLD #243570: a section's `offset`/`size` are not checked against the
/// file; ld64.lld copies the bytes after the input buffer into the output.
#[test]
fn lld_243570_section_data_past_file_is_an_error() {
    let Some(lab) = Lab::new() else { return };
    controls_link(&lab);
    // __text's size (file offset 144): 9 -> 223, past the end of the file.
    let control = lab.path("control-arm64.o");
    let big = patched(&lab, &control, "big.o", 144, &223u64.to_le_bytes());
    rejects(&lab, "arm64", &big);
}

/// LLD #243574: `LC_SEGMENT_64`'s `nsects` is not checked against its
/// `cmdsize`, so section headers are read from past the input.
#[test]
fn lld_243574_section_headers_past_command_are_an_error() {
    let Some(lab) = Lab::new() else { return };
    controls_link(&lab);
    let object = lab.yaml("nsects.o", &edit(X86_64, &[("nsects:          1", "nsects:          130")]));
    rejects(&lab, "x86_64", &object);
}

/// LLD #243587: symbol names are read as C strings from `strtab + n_strx`
/// without checking `strsize`, so an `n_strx` past the string table reads
/// past the input.
#[test]
fn lld_243587_symbol_name_offset_past_string_table_is_an_error() {
    let Some(lab) = Lab::new() else { return };
    controls_link(&lab);
    let object = lab.yaml("strx.o", &edit(ARM64, &[BRANCH26, ("n_strx:          17", "n_strx:          35")]));
    rejects(&lab, "arm64", &object);
}

/// LLD #243603: the symbol table is taken as `(symoff, nsyms)` without
/// checking it against the file; a large `nsyms` reads past the input.
#[test]
fn lld_243603_symbol_table_past_file_is_an_error() {
    let Some(lab) = Lab::new() else { return };
    controls_link(&lab);
    for nsyms in ["36866", "60"] {
        let replacement = format!("nsyms:           {nsyms}");
        let object = lab.yaml(&format!("nsyms{nsyms}.o"), &edit(X86_64, &[("nsyms:           2", &replacement)]));
        rejects(&lab, "x86_64", &object);
    }
}

/// An x86-64 object whose `__eh_frame` holds one CIE and one FDE with the
/// 8-byte PC-relative PC-begin `pc_begin` for `_main` (3 bytes long).
fn eh_frame_object(lab: &Lab, name: &str, pc_begin: &str) -> std::path::PathBuf {
    let source = format!(
        ".text\n.globl _main\n_main:\n  pushq %rbp\n  popq %rbp\n  retq\n\
         .section __TEXT,__eh_frame,coalesced,no_toc+strip_static_syms+live_support\n\
         Lcie:\n  .long Lcie_end - Lcie_start\nLcie_start:\n  .long 0\n  .byte 1\n  .asciz \"zR\"\n\
         \x20 .byte 1\n  .byte 0x78\n  .byte 16\n  .byte 1\n  .byte 0x10\n  .byte 0x0c, 7, 8\n  .byte 0x90, 1\n\
         \x20 .p2align 3\nLcie_end:\n\
         Lfde:\n  .long Lfde_end - Lfde_start\nLfde_start:\n  .long Lfde_start - Lcie\n  .quad {pc_begin}\n\
         \x20 .quad 3\n  .byte 0\n  .p2align 3\nLfde_end:\n"
    );
    lab.asm("x86_64-apple-macos11", name, &source)
}

/// The version word of `path`'s `__unwind_info`, if it has one.
fn unwind_version(path: &Path) -> Option<u64> {
    let text = objdump(&["--unwind-info"], path);
    let line = text.lines().find(|l| l.trim_start().starts_with("Version:"))?;
    Some(u64::from_str_radix(line.split_whitespace().last()?.trim_start_matches("0x"), 16).unwrap())
}

/// LLD #243297: an `__eh_frame` FDE whose PC-begin lies outside every
/// section makes ld64.lld assert in `findSymbolAtOffset`; llvm-jitlink
/// rejects the same object. The link should fail with an error, or at least
/// not write a broken `__unwind_info`.
#[test]
fn lld_243297_fde_pc_begin_outside_sections_is_rejected() {
    let Some(lab) = Lab::new() else { return };
    let good = eh_frame_object(&lab, "good", "_main - .");
    let path = lab.link_ok("x86_64", "good.dylib", &[&good], &dylib_flags());
    assert_eq!(unwind_version(&path), Some(1), "the well-formed FDE");
    let bad = eh_frame_object(&lab, "bad", "0x1000000000000000");
    let out = lab.link("x86_64", "bad.dylib", &[&bad], &dylib_flags());
    let stderr = String::from_utf8_lossy(&out.stderr);
    if out.status.success() {
        let version = unwind_version(&lab.path("bad.dylib"));
        assert!(version.is_none_or(|v| v == 1), "linked with a broken __unwind_info (version {version:?})");
    } else {
        assert!(stderr.contains("error"), "failed without an error:\n{stderr}");
    }
}

/// ld64.lld refuses an `__eh_frame` it cannot read to its end. Bald copied
/// it, and a record with a bad length then hid the frames of every object
/// after it from the unwinder.
#[test]
fn unreadable_eh_frame_records_are_rejected() {
    let Some(lab) = Lab::new() else { return };
    for (name, records, message) in [
        ("overrun", ".long 20, 0", "overruns the section"),
        ("short", ".long 3\n.byte 0, 0, 0", "shorter than the 4-byte id"),
        ("truncated", ".byte 1", "truncated initial length"),
        ("dwarf64", ".long 0xffffffff\n.quad 16\n.quad 0\n.byte 1\n.space 7", "64-bit DWARF format"),
        ("version", ".long 12, 0\n.byte 9\n.space 7", "version 9, not 1 or 3"),
    ] {
        let source = format!(".globl _main\n_main:\n  ret\n.section __TEXT,__eh_frame\n{records}\n");
        for arch in ["arm64", "x86_64"] {
            let object = lab.asm(&format!("{arch}-apple-macos11"), &format!("{name}-{arch}"), &source);
            let stderr = rejects(&lab, arch, &object);
            assert!(stderr.contains("malformed __eh_frame") && stderr.contains(message), "{stderr}");
        }
    }
}

/// dyld binds only 8-byte pointers. A 4-byte reference to a dylib's symbol
/// was refused, but a 1- or 2-byte one was left zero without a word.
#[test]
fn narrow_references_to_imports_are_rejected() {
    let Some(lab) = Lab::new() else { return };
    for arch in ["arm64", "x86_64"] {
        for (directive, linked) in [(".quad", true), (".long", false), (".short", false), (".byte", false)] {
            let name = format!("import{directive}-{arch}");
            let source = format!(".data\n.p2align 3\n.globl _data\n_data: {directive} _imported\n.space 8\n");
            let object = lab.asm(&format!("{arch}-apple-macos11"), &name, &source);
            let out = lab.link(arch, &format!("{name}.dylib"), &[&object], &dylib_flags());
            assert_eq!(out.status.success(), linked, "{name}: {}", String::from_utf8_lossy(&out.stderr));
        }
    }
}
