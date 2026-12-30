#![cfg(target_os = "linux")]

use crate::support::{assemble, link, linked};
use bald_test_support_drivers::{CheckedCommand, scratch_dir};
use bald_test_support_incremental::crel::{sleb, uleb};
use std::path::Path;
use std::process::Command;

fn readelf(args: &[&str], image: &Path) -> String {
    let out = Command::new("llvm-readelf").args(args).arg(image).checked_output();
    String::from_utf8(out.stdout).unwrap()
}

/// Section header names and types (`.relr.dyn RELR`, ...).
fn section_types(image: &Path) -> Vec<(String, String)> {
    readelf(&["-S", "-W"], image)
        .lines()
        .filter_map(|line| {
            let line = line.trim_start();
            let rest = line.strip_prefix('[')?;
            let (_, rest) = rest.split_once(']')?;
            let mut fields = rest.split_whitespace();
            Some((fields.next()?.to_string(), fields.next()?.to_string()))
        })
        .collect()
}

fn has_relr(image: &Path) -> bool {
    readelf(&["-d"], image).contains("(RELR)")
}

/// `(section, type)` for each relocation record `llvm-readelf -r` prints
/// with an explicit type, including records in APS2 tables.
fn relocations(image: &Path) -> Vec<(String, String)> {
    let mut section = String::new();
    let mut out = Vec::new();
    for line in readelf(&["-r", "-W"], image).lines() {
        if let Some(rest) = line.strip_prefix("Relocation section '") {
            section = rest.split('\'').next().unwrap().to_string();
        } else if let Some(kind) = line.split_whitespace().nth(2).filter(|kind| kind.starts_with("R_")) {
            out.push((section.clone(), kind.to_string()));
        }
    }
    out
}

const RELATIVE_DATA: &str = "\
.text
.globl f
f: ret
.data
.p2align 3
p: .quad p
.quad f
";

#[test]
fn lld_mode_pack_relative_relocs_outranks_pack_dyn_relocs() {
    let dir = &scratch_dir();
    assemble(dir, "x86_64-linux-gnu", "t", RELATIVE_DATA);
    for (flags, relr, android) in [
        (&["--pack-dyn-relocs=unknown", "--pack-dyn-relocs=none"][..], false, false),
        (&["-z", "pack-relative-relocs", "--pack-dyn-relocs=unknown"][..], true, false),
        (&["-z", "pack-relative-relocs", "--pack-dyn-relocs=none"][..], true, false),
        (&["--pack-dyn-relocs=relr", "-z", "nopack-relative-relocs"][..], true, false),
        (&["-z", "pack-relative-relocs", "--pack-dyn-relocs=android"][..], true, false),
        (&["--pack-dyn-relocs=android", "-z", "pack-relative-relocs"][..], true, false),
        (&["--pack-dyn-relocs=android+relr", "-z", "nopack-relative-relocs"][..], true, true),
    ] {
        let mut args = vec!["-shared", "t.o", "-o", "t.so"];
        args.extend_from_slice(flags);
        linked(dir, "ld.lld", &args);
        let image = dir.join("t.so");
        let types = section_types(&image);
        assert_eq!(has_relr(&image), relr, "{flags:?}: DT_RELR presence; sections {types:?}");
        assert_eq!(
            types.iter().any(|(_, kind)| kind == "ANDROID_RELA"),
            android,
            "{flags:?}: APS2; sections {types:?}"
        );
    }
    std::fs::remove_file(dir.join("t.so")).unwrap();
    let rejected = link(
        dir,
        "ld.lld",
        &[
            "-shared",
            "t.o",
            "-o",
            "t.so",
            "-z",
            "pack-relative-relocs",
            "--pack-dyn-relocs=unknown",
            "-z",
            "nopack-relative-relocs",
        ],
    );
    assert!(!rejected.status.success());
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("unknown --pack-dyn-relocs format: unknown"));
    assert!(!dir.join("t.so").exists());
}

#[test]
fn lld_mode_pack_dyn_relocs_relr_does_not_need_glibc_abi_dt_relr() {
    let dir = &scratch_dir();
    assemble(dir, "x86_64-linux-gnu", "libc", ".text\n.globl puts\n.type puts,@function\nputs: ret\n");
    std::fs::write(
        dir.join("libc.ver"),
        "GLIBC_2.2.5 { global: puts; local: *; };\nGLIBC_ABI_DT_RELR { } GLIBC_2.2.5;\n",
    )
    .unwrap();
    linked(
        dir,
        "ld.lld",
        &["-shared", "-soname", "libc.so.6", "--version-script", "libc.ver", "libc.o", "-o", "libc.so.6"],
    );
    assemble(dir, "x86_64-linux-gnu", "t", &format!("{RELATIVE_DATA}.text\ng: jmp puts@PLT\n"));
    linked(dir, "ld.lld", &["-shared", "--pack-dyn-relocs=relr", "t.o", "libc.so.6", "-o", "relr.so"]);
    linked(dir, "ld.lld", &["-shared", "-z", "pack-relative-relocs", "t.o", "libc.so.6", "-o", "z.so"]);
    assert!(has_relr(&dir.join("relr.so")));
    assert!(readelf(&["-V"], &dir.join("z.so")).contains("GLIBC_ABI_DT_RELR"), "control: -z pack-relative-relocs");
    let versions = readelf(&["-V"], &dir.join("relr.so"));
    assert!(
        !versions.contains("GLIBC_ABI_DT_RELR"),
        "--pack-dyn-relocs=relr must not need GLIBC_ABI_DT_RELR:\n{versions}"
    );
}

/// Both linkers require GLIBC_ABI_DT_RELR of a libc.so.* the output needs a
/// GLIBC_2.* version from even when that libc does not define it, so an old
/// glibc refuses the image instead of leaving RELR words unrelocated (LLD 23
/// and GNU ld 2.44).
#[test]
fn pack_relative_relocs_needs_glibc_abi_dt_relr_of_an_old_libc() {
    let dir = &scratch_dir();
    assemble(dir, "x86_64-linux-gnu", "libc", ".text\n.globl puts\n.type puts,@function\nputs: ret\n");
    std::fs::write(dir.join("libc.ver"), "GLIBC_2.2.5 { global: puts; local: *; };\n").unwrap();
    let libc = ["-shared", "-soname", "libc.so.6", "--version-script", "libc.ver", "libc.o", "-o", "libc.so.6"];
    linked(dir, "ld.lld", &libc);
    assert!(!readelf(&["-V"], &dir.join("libc.so.6")).contains("GLIBC_ABI_DT_RELR"));
    assemble(dir, "x86_64-linux-gnu", "t", &format!("{RELATIVE_DATA}.text\ng: jmp puts@PLT\n"));
    for flavor in ["ld.lld", "ld"] {
        let out = format!("{flavor}.pie");
        linked(dir, flavor, &["-pie", "-z", "pack-relative-relocs", "t.o", "libc.so.6", "-o", &out]);
        assert!(has_relr(&dir.join(&out)), "{flavor}");
        let versions = readelf(&["-V"], &dir.join(&out));
        assert!(versions.contains("GLIBC_2.2.5") && versions.contains("GLIBC_ABI_DT_RELR"), "{flavor}:\n{versions}");
    }
}

#[test]
fn lld_mode_android_packing_keeps_irelative_in_rela_plt() {
    let dir = &scratch_dir();
    assemble(
        dir,
        "x86_64-linux-gnu",
        "t",
        ".text\n.globl lf\n.type lf,@gnu_indirect_function\nlf: ret\n.globl _start\n_start: call lf@PLT\nret\n\
         .data\n.p2align 3\nq: .quad q\n",
    );
    for mode in ["--pack-dyn-relocs=android", "--pack-dyn-relocs=android+relr"] {
        linked(dir, "ld.lld", &["-pie", mode, "t.o", "-o", "t"]);
        let relocs = relocations(&dir.join("t"));
        let irelative: Vec<_> = relocs.iter().filter(|(_, kind)| kind == "R_X86_64_IRELATIVE").collect();
        assert_eq!(irelative.len(), 1, "{mode}: {relocs:?}");
        assert_eq!(irelative[0].0, ".rela.plt", "{mode}: IRELATIVE must stay out of the APS2 table: {relocs:?}");
    }
}

/// glibc reads DT_PLTGOT wherever DT_JMPREL is, and on LoongArch and RISC-V writes two words there: a static PIE without
/// the tag crashed at start-up. LLD writes it too.
#[test]
fn lld_mode_irelative_records_alone_come_with_loader_words() {
    let dir = &scratch_dir();
    for (triple, call, word, reserved) in [
        ("x86_64-linux-gnu", "call lf@PLT", ".quad", 24),
        ("aarch64-linux-gnu", "bl lf", ".quad", 24),
        ("loongarch64-linux-gnu", "bl lf", ".quad", 16),
        ("riscv64-linux-gnu", "call lf", ".quad", 16),
        ("s390x-linux-gnu", "brasl %r14, lf@PLT", ".quad", 24),
    ] {
        let source = format!(
            ".text\n.globl lf\n.type lf,@gnu_indirect_function\nlf: nop\n.globl _start\n_start: {call}\n\
             .data\n.p2align 3\nq: {word} q\n"
        );
        assemble(dir, triple, "t", &source);
        linked(dir, "ld.lld", &["-pie", "--pack-dyn-relocs=android+relr", "t.o", "-o", "t"]);
        let tags = readelf(&["-d"], &dir.join("t"));
        assert!(tags.contains("(JMPREL)") && tags.contains("(PLTGOT)"), "{triple}:\n{tags}");
        assert!(tags.contains("BIND_NOW"), "{triple}:\n{tags}");
        let value = tags.lines().find(|line| line.contains("(PLTGOT)")).unwrap().split_whitespace().last().unwrap();
        let sections = readelf(&["-S", "-W"], &dir.join("t"));
        let table = sections.lines().find(|line| line.contains(" .got.plt ")).unwrap_or_else(|| panic!("{sections}"));
        let mut fields = table.split_once("PROGBITS").unwrap().1.split_whitespace();
        let address = u64::from_str_radix(fields.next().unwrap(), 16).unwrap();
        let size = u64::from_str_radix(fields.nth(1).unwrap(), 16).unwrap();
        assert_eq!(value, format!("{address:#x}"), "{triple}:\n{sections}");
        assert_eq!(size, reserved, "{triple}:\n{sections}");
    }
}

#[test]
fn gnu_mode_pack_relative_relocs_is_ignored_where_gnu_ld_lacks_relr() {
    let dir = &scratch_dir();
    for (triple, emulation, word) in [
        ("armv7a-linux-gnueabihf", "armelf_linux_eabi", ".long"),
        ("riscv64-linux-gnu", "elf64lriscv", ".quad"),
        ("powerpc-linux-gnu", "elf32ppclinux", ".long"),
    ] {
        assemble(dir, triple, "t", &format!(".data\n.p2align 3\nx: {word} x\n{word} x\n"));
        let out = link(dir, "ld", &["-m", emulation, "-shared", "-z", "pack-relative-relocs", "t.o", "-o", "t.so"]);
        assert!(out.status.success(), "{emulation}: {}", String::from_utf8_lossy(&out.stderr));
        assert!(!has_relr(&dir.join("t.so")), "{emulation}: GNU ld ignores -z pack-relative-relocs here");
    }
}

#[test]
fn even_unaligned_relative_relocations_are_packed_as_relr() {
    let dir = &scratch_dir();
    assemble(dir, "x86_64-linux-gnu", "t", ".data\n.p2align 3\np: .quad p\n.byte 0, 0\n.quad p\n.byte 0\n.quad p\n");
    for flavor in ["ld.lld", "ld"] {
        linked(dir, flavor, &["-shared", "-z", "pack-relative-relocs", "t.o", "-o", "t.so"]);
        let relocs = relocations(&dir.join("t.so"));
        let rela: Vec<_> = relocs.iter().filter(|(section, _)| section == ".rela.dyn").collect();
        // Only the odd-addressed record at .data+0x13 stays unpacked.
        assert_eq!(rela.len(), 1, "{flavor}: {relocs:?}");
    }
}

/// An x86-64 GOT load relaxed to `lea` is emitted as R_X86_64_PC32, as GNU
/// ld does (LLD #162610); AArch64's relaxed TLS sites keep their input types.
#[test]
fn lld_mode_emit_relocs_describes_relaxed_x86_sites() {
    let dir = &scratch_dir();
    assemble(
        dir,
        "x86_64-linux-gnu",
        "x",
        ".text\n.globl _start\n_start:\nmovq foo@GOTPCREL(%rip), %rax\nret\n.globl foo\nfoo: ret\n",
    );
    linked(dir, "ld.lld", &["--emit-relocs", "x.o", "-o", "x"]);
    let x86 = relocations(&dir.join("x"));
    assert_eq!(
        x86.iter().find(|(section, _)| section == ".rela.text").map(|(_, kind)| kind.as_str()),
        Some("R_X86_64_PC32"),
        "{x86:?}"
    );
    assemble(
        dir,
        "aarch64-linux-gnu",
        "a",
        ".text\n.globl _start\n_start:\nadrp x0, :gottprel:tv\nldr x0, [x0, :gottprel_lo12:tv]\nret\n\
         .section .tbss,\"awT\",@nobits\n.globl tv\ntv: .zero 4\n",
    );
    linked(dir, "ld.lld", &["--emit-relocs", "a.o", "-o", "a"]);
    let a64: Vec<_> = relocations(&dir.join("a")).into_iter().map(|(_, kind)| kind).collect();
    assert_eq!(a64, ["R_AARCH64_TLSIE_ADR_GOTTPREL_PAGE21", "R_AARCH64_TLSIE_LD64_GOTTPREL_LO12_NC"]);
}

/// The dynamic view expands RELR into ordinary Offset/Info rows on both
/// LLVM 18 and newer versions, where `-r` prints a separate bitmap table.
/// Use Info directly because older LLVM lacks names for some relocations.
fn dynamic_records(image: &Path, wide: bool) -> (Vec<(u64, u64)>, usize) {
    let mut relr = false;
    let mut packed = 0;
    let records = readelf(&["--dyn-relocations", "-W"], image)
        .lines()
        .filter_map(|line| {
            if line.starts_with('\'') {
                relr = line.starts_with("'RELR'");
                return None;
            }
            let mut fields = line.split_whitespace();
            let offset = u64::from_str_radix(fields.next()?, 16).ok()?;
            let info = u64::from_str_radix(fields.next()?, 16).ok()?;
            packed += usize::from(relr);
            Some((offset, if wide { info & 0xffff_ffff } else { info & 0xff }))
        })
        .collect();
    (records, packed)
}

fn dynamic_types(image: &Path, wide: bool) -> Vec<(u64, u64)> {
    dynamic_records(image, wide).0
}

#[test]
fn aarch64_relr_includes_the_got_slot_for_a_symbol_plus_an_addend() {
    use bald_test_support_host_tools::elf_image::Image;

    let dir = &scratch_dir();
    assemble(
        dir,
        "aarch64-linux-gnu",
        "addend",
        ".data\n.balign 8\nx: .quad x, x, x\n.text\n.globl read\nread:\n\
         adrp x0, :got:x+8\nldr x0, [x0,:got_lo12:x+8]\nret\n",
    );
    for pack in ["pack-relative-relocs", "nopack-relative-relocs"] {
        linked(
            dir,
            "ld.bfd",
            &["-m", "aarch64linux", "-shared", "--no-relax", "-z", pack, "addend.o", "-o", "addend.so"],
        );
        let path = dir.join("addend.so");
        let image = Image::read(&path);
        let x = image.symbol("x");
        let got = image.expect(".got");
        let slot = got.addr + 8;
        let (mut records, packed) = dynamic_records(&path, true);
        records.sort_unstable();
        let mut expected = [slot, x, x + 8, x + 16];
        expected.sort_unstable();
        assert_eq!(records, expected.map(|site| (site, 1027)), "{pack}");
        if pack == "pack-relative-relocs" {
            assert!(has_relr(&path));
            assert_eq!(packed, expected.len());
            assert!(image.has(".relr.dyn"));
            let mut places = bald_test_support_elf::elf_debug::relr_places(&path);
            places.sort_unstable();
            assert_eq!(places, expected);
            let value = u64::from_le_bytes(image.contents(got)[8..16].try_into().unwrap());
            assert_eq!(value, x + 8);
        } else {
            assert!(!has_relr(&path));
            let record = image.records(".rela.dyn").into_iter().find(|r| r.offset == slot).unwrap();
            assert_eq!(record.addend, x + 8);
        }
    }
}

#[test]
fn ppc64_relr_applies_only_to_whole_words() {
    let dir = &scratch_dir();
    // GNU ADDR32 stays in RELA. A whole-word operation at its address
    // would also touch the adjacent constant, even with packing disabled.
    for (triple, emulation, sentinel) in
        [("powerpc64le-linux-gnu", "elf64lppc", "bebafeca"), ("powerpc64-linux-gnu", "elf64ppc", "cafebabe")]
    {
        assemble(dir, triple, "mixed", ".data\n.balign 8\nx: .long x\n.long 0xcafebabe\n.quad x\n.quad x\n.quad x\n");
        for pack in ["pack-relative-relocs", "nopack-relative-relocs"] {
            linked(
                dir,
                "ld.bfd",
                &["-m", emulation, "-shared", "--no-apply-dynamic-relocs", "-z", pack, "mixed.o", "-o", "mixed.so"],
            );
            let image = dir.join("mixed.so");
            let (mut entries, packed) = dynamic_records(&image, true);
            entries.sort_unstable();
            let base = entries[0].0;
            assert_eq!(entries, [(base, 1), (base + 8, 22), (base + 16, 22), (base + 24, 22)], "{triple} {pack}");
            assert_eq!(packed, if pack == "pack-relative-relocs" { 3 } else { 0 });
            if packed > 0 {
                let mut places = bald_test_support_elf::elf_debug::relr_places(&image);
                places.sort_unstable();
                assert_eq!(places, [base + 8, base + 16, base + 24]);
            }
            let data = readelf(&["-x", ".data"], &image);
            assert!(data.contains(&format!("00000000 {sentinel}")), "{triple} {pack}: {data}");
        }
    }
}

#[test]
fn gnu_mode_misaligned_dynamic_words_use_unaligned_relocation_types() {
    let dir = &scratch_dir();
    let source = ".text\n.globl gf\ngf: nop\n.data\n.p2align 3\nx: .zero 8\n.byte 0\nWORD x\nWORD gf\n";
    // (triple, emulation, wide, word directive, unaligned type)
    for (triple, emulation, wide, word, unaligned) in [
        ("sparc64-linux-gnu", "elf64_sparc", true, ".quad", 54u64),
        ("powerpc64le-linux-gnu", "elf64lppc", true, ".quad", 43),
        ("powerpc-linux-gnu", "elf32ppclinux", false, ".long", 24),
    ] {
        assemble(dir, triple, "t", &source.replace("WORD", word));
        linked(dir, "ld", &["-m", emulation, "-shared", "t.o", "-o", "t.so"]);
        let relocs = dynamic_types(&dir.join("t.so"), wide);
        assert_eq!(relocs.len(), 2, "{emulation}: {relocs:?}");
        for (offset, kind) in &relocs {
            assert_ne!(offset % if wide { 8 } else { 4 }, 0, "{emulation}: {relocs:?}");
            assert_eq!(*kind, unaligned, "{emulation}: misaligned word at {offset:#x}: {relocs:?}");
        }
    }
}

const PROTECTED_WORDS: &str = ".text\n.globl pf\n.protected pf\n.type pf,@function\npf: nop\n\
.data\n.globl pd\n.protected pd\n.type pd,@object\n.size pd,8\npd: .zero 8\n.p2align 3\nWORD pd\nWORD pf\n";

/// A protected symbol cannot be interposed, so words naming one are
/// RELATIVE in GNU mode too (GNU ld 2.44 writes symbolic R_X86_64_64 /
/// R_386_32 and, on PowerPC, for the function; PR 33260).
#[test]
fn gnu_mode_x86_data_words_naming_protected_symbols_are_relative() {
    let dir = &scratch_dir();
    for (triple, emulation, word, relative) in
        [("x86_64-linux-gnu", "elf_x86_64", ".quad", 8u64), ("i386-linux-gnu", "elf_i386", ".long", 8)]
    {
        assemble(dir, triple, "t", &PROTECTED_WORDS.replace("WORD", word));
        linked(dir, "ld", &["-m", emulation, "-shared", "t.o", "-o", "t.so"]);
        let kinds: Vec<_> =
            dynamic_types(&dir.join("t.so"), triple.starts_with("x86_64")).into_iter().map(|(_, kind)| kind).collect();
        assert_eq!(kinds, [relative, relative], "{emulation}");
    }
}

#[test]
fn gnu_mode_ppc_data_words_bind_protected_symbols_locally() {
    let dir = &scratch_dir();
    for (triple, emulation, wide, word, relative) in [
        ("powerpc64le-linux-gnu", "elf64lppc", true, ".quad", 22u64),
        ("powerpc-linux-gnu", "elf32ppclinux", false, ".long", 22),
    ] {
        assemble(dir, triple, "t", &PROTECTED_WORDS.replace("WORD", word));
        linked(dir, "ld", &["-m", emulation, "-shared", "t.o", "-o", "t.so"]);
        let mut relocs = dynamic_types(&dir.join("t.so"), wide);
        relocs.sort_unstable();
        let kinds: Vec<_> = relocs.into_iter().map(|(_, kind)| kind).collect();
        assert_eq!(kinds, [relative, relative], "{emulation}: (pd, pf)");
    }
}

/// Rewrite every SHT_RELA section of a little-endian ELF32 object as
/// SHT_CREL (LLVM's encoding: shift 0, explicit addends), appended at the end.
fn elf32_rela_to_crel(object: &[u8]) -> Vec<u8> {
    let half = |at: usize| usize::from(u16::from_le_bytes(object[at..at + 2].try_into().unwrap()));
    let word = |bytes: &[u8], at: usize| u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap());
    let shoff = word(object, 32) as usize;
    let (shentsize, shnum) = (half(46), half(48));
    let mut out = object.to_vec();
    for index in 0..shnum {
        let header = shoff + index * shentsize;
        if word(&out, header + 4) != 4 {
            continue;
        }
        let (offset, size) = (word(&out, header + 16) as usize, word(&out, header + 20) as usize);
        let mut crel = Vec::new();
        uleb((size / 12) as u64 * 8 + 4, &mut crel);
        let (mut at, mut symbol, mut kind, mut addend) = (0u32, 0u32, 0u32, 0i32);
        for record in object[offset..offset + size].as_chunks::<12>().0 {
            let (r_offset, info, r_addend) = (word(record, 0), word(record, 4), word(record, 8) as i32);
            let delta = u64::from(r_offset.wrapping_sub(at));
            at = r_offset;
            let flags = u8::from(info >> 8 != symbol)
                | (u8::from(info & 0xff != kind) << 1)
                | (u8::from(r_addend != addend) << 2);
            if delta < 0x10 {
                crel.push((delta as u8) << 3 | flags);
            } else {
                crel.push(((delta << 3) as u8 & 0x7f) | 0x80 | flags);
                uleb(delta >> 4, &mut crel);
            }
            if flags & 1 != 0 {
                sleb(i64::from((info >> 8).wrapping_sub(symbol) as i32), &mut crel);
                symbol = info >> 8;
            }
            if flags & 2 != 0 {
                sleb(i64::from((info & 0xff).wrapping_sub(kind) as i32), &mut crel);
                kind = info & 0xff;
            }
            if flags & 4 != 0 {
                sleb(i64::from(r_addend.wrapping_sub(addend)), &mut crel);
                addend = r_addend;
            }
        }
        while !out.len().is_multiple_of(4) {
            out.push(0);
        }
        let start = out.len() as u32;
        out.extend_from_slice(&crel);
        out[header + 4..header + 8].copy_from_slice(&0x4000_0014u32.to_le_bytes());
        out[header + 16..header + 20].copy_from_slice(&start.to_le_bytes());
        out[header + 20..header + 24].copy_from_slice(&(crel.len() as u32).to_le_bytes());
        out[header + 36..header + 40].copy_from_slice(&0u32.to_le_bytes());
    }
    out
}

#[test]
fn elf32_crel_input_links_like_rela() {
    let dir = &scratch_dir();
    let rela = assemble(
        dir,
        "riscv32-linux-gnu",
        "rela",
        ".text\n.globl f\nf: nop\n.data\n.p2align 2\nx: .zero 64\n.long x+4\n.long f\n.long x-8\n.zero 100\n.long ext+3\n",
    );
    std::fs::write(dir.join("crel.o"), elf32_rela_to_crel(&std::fs::read(&rela).unwrap())).unwrap();
    linked(dir, "ld.lld", &["-shared", "rela.o", "-o", "rela.so"]);
    let out = link(dir, "ld.lld", &["-shared", "crel.o", "-o", "crel.so"]);
    assert!(out.status.success(), "ELF32 CREL input: {}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(
        readelf(&["-r", "-x", ".data"], &dir.join("crel.so")),
        readelf(&["-r", "-x", ".data"], &dir.join("rela.so"))
    );
}

#[test]
fn lld_mode_android_typed_input_section_is_not_taken_for_the_packed_table() {
    let dir = &scratch_dir();
    assemble(
        dir,
        "x86_64-linux-gnu",
        "t",
        ".section .foo,\"a\",@0x60000002\n.quad 1,2,3\n.data\n.p2align 3\np: .quad p\n",
    );
    let out = link(dir, "ld.lld", &["-shared", "--pack-dyn-relocs=android", "t.o", "-o", "t.so"]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let headers = readelf(&["-S", "-W"], &dir.join("t.so"));
    let foo: Vec<_> =
        headers.lines().find(|line| line.contains(" .foo ")).unwrap().split_whitespace().rev().take(4).collect();
    // Reversed `ES Flg Lk Inf Al` tail: Al, Inf, Lk, Flg.
    assert_eq!(foo[2], "0", ".foo keeps sh_link 0: {foo:?}");
}

/// Derive the loader's addresses from the emitted tags. A second link moves
/// one site within a bitmap without growing the table. An odd site must stay
/// in RELA, and a script may remove the input's alignment guarantee entirely.
#[test]
fn relr_sites_follow_placement_even_when_the_reservation_does_not_change() {
    use bald_elf_types::{DT_RELR, DT_RELRENT, DT_RELRSZ, R_X86_64_RELATIVE};
    use bald_test_support_host_tools::elf_image::Image;
    let dir = &scratch_dir();
    std::fs::write(dir.join("cap.ld"), "SECTIONS { .data : SUBALIGN(1) { *(.data) } } INSERT AFTER .text;").unwrap();
    for (cap, got) in [(false, false), (false, true), (true, false)] {
        let mut previous = None;
        for gap in [0, 8] {
            let code = if got { "movq target@GOTPCREL(%rip), %rax" } else { "" };
            assemble(
                dir,
                "x86_64-linux-gnu",
                "move",
                &format!(
                    ".text\n.globl _start\n_start:\n{code}\nret\ntarget: ret\n.data\n.p2align 3\n\
                 first: .quad target+1\n.space {gap}\nsecond: .quad target+2\n.space {}\nodd: .quad target+3\n",
                    9 - gap
                ),
            );
            let mut args = vec!["-pie", "--no-relax", "--pack-dyn-relocs=relr", "move.o", "-o", "moved"];
            if cap {
                args.extend(["-T", "cap.ld"]);
            }
            linked(dir, "ld.lld", &args);
            let image = Image::read(&dir.join("moved"));
            let tags = image.dynamic();
            let syms = image.symbols();
            let mut ordinary = Vec::new();
            for record in image.records(".rela.dyn") {
                assert_eq!(record.kind, R_X86_64_RELATIVE);
                ordinary.push((record.offset, record.addend));
            }
            ordinary.sort_unstable();
            let target = syms["target"];
            let first = syms["first"];
            let second = syms["second"];
            assert_eq!(second - first, 8 + gap);
            let mut expected = vec![(syms["odd"], target + 3)];
            if cap {
                expected.extend([(first, target + 1), (second, target + 2)]);
                expected.sort_unstable();
                assert_eq!(ordinary, expected);
                assert!(!tags.contains_key(&(DT_RELR as u64)));
                assert!(!image.has(".relr.dyn"));
                continue;
            }
            assert_eq!(ordinary, expected);
            let table = image.expect(".relr.dyn");
            assert_eq!(tags[&(DT_RELR as u64)], table.addr);
            assert_eq!(tags[&(DT_RELRSZ as u64)], table.size);
            assert_eq!(tags[&(DT_RELRENT as u64)], 8);
            let mut sites = Vec::new();
            let mut cursor = None;
            let bytes = image.contents(table);
            let (words, tail) = bytes.as_chunks::<8>();
            assert!(tail.is_empty());
            for &entry in words {
                let w = u64::from_le_bytes(entry);
                if w & 1 == 0 {
                    sites.push(w);
                    cursor = Some(w.checked_add(8).unwrap());
                } else {
                    let start = cursor.expect("literal before bitmap");
                    for i in 0..63 {
                        if w & (2 << i) != 0 {
                            sites.push(start + 8 * i);
                        }
                    }
                    cursor = Some(start.checked_add(504).unwrap());
                }
            }
            let mut wanted = vec![first, second];
            if got {
                let section = image.expect(".got");
                assert_eq!(section.size, 8);
                wanted.push(section.addr);
                wanted.sort_unstable();
            }
            assert_eq!(sites, wanted);
            if let Some(old) = previous.replace(bytes.to_vec()) {
                assert_eq!(old.len(), bytes.len());
                assert_ne!(old, bytes);
            }
        }
    }
}

/// A script can put the last two sites in range while the cursor *after*
/// their bitmap no longer fits. The writer emits the right addresses.
/// Incremental rewrite requires the entire window and must refuse cleanly.
#[test]
fn relr_rewrite_checks_the_cursor_of_the_linked_image() {
    use bald_elf_replace_elf::Writes;
    use bald_elf_replace_image::Image as Input;
    use bald_elf_replace_relr::{relatives, rewrite};
    use bald_elf_replace_spans::cursor::Area;
    use bald_elf_replace_state::State;
    use bald_elf_types::R_X86_64_RELATIVE;
    use bald_test_support_host_tools::elf_image::Image;

    let dir = &scratch_dir();
    assemble(
        dir,
        "x86_64-linux-gnu",
        "high",
        ".text\n.globl _start\n_start: ret\n.data\n.p2align 3\n.quad _start\n.quad _start\n",
    );
    for base in [u64::MAX - 519, u64::MAX - 511] {
        let script = format!("SECTIONS {{ .data {base:#x} : {{ *(.data) }} }} INSERT AFTER .dynamic;");
        std::fs::write(dir.join("high.ld"), script).unwrap();
        linked(dir, "ld.lld", &["-pie", "--pack-dyn-relocs=relr", "high.o", "-T", "high.ld", "-o", "high"]);
        let path = dir.join("high");
        let image = Image::read(&path);
        let relr = image.expect(".relr.dyn");
        assert_eq!(image.expect(".data").addr, base);
        assert_eq!(image.contents(relr), [base.to_le_bytes(), 3u64.to_le_bytes()].concat());
        let data = std::fs::read(path).unwrap();
        let parsed = Input::parse(&data, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
        let area = Area::new(relr.addr, relr.offset, 16, 16).unwrap();
        let mut state = State { relr: area, ..State::default() };
        let mut writes = Writes::default();
        let result = rewrite(&parsed, &mut state, &|_| false, &[], R_X86_64_RELATIVE, true, &mut writes);
        if base.checked_add(512).is_some() {
            let places: Vec<_> = relatives(&parsed, R_X86_64_RELATIVE).iter().map(|r| r.offset).collect();
            assert_eq!(places, [base, base + 8]);
            let (remaining, extent) = result.unwrap();
            assert!(remaining.is_empty());
            assert_eq!(extent, Some((relr.addr, relr.offset, 16)));
        } else {
            assert!(result.is_err());
            assert!(writes.bytes.is_empty());
            assert_eq!(state.relr.used(), 16);
        }
    }
}

/// An input section called `.relr.dyn` keeps its own bytes beside the linker's
/// table. The two shared one section, whose size counted only the table: a
/// small input was overwritten, a larger one ended in an internal error.
#[test]
fn an_input_named_relr_dyn_does_not_share_the_packed_table() {
    let target = bald_test_support_drivers::gcc::X86_64;
    if !target.usable() {
        return;
    }
    let dir = &scratch_dir();
    let bin = bald_test_support_drivers::gcc::bald_bin(dir, &["ld.bfd", "ld.lld"]);
    for (count, sum) in [(1, 1), (100, 5050)] {
        let source = format!(
            "#include <stdio.h>\n\
             __asm__(\".section .relr.dyn,\\\"a\\\",@progbits\\n.balign 8\\nmine:\\n\"\n\
             \".set i, 1\\n.rept {count}\\n.quad i\\n.set i, i + 1\\n.endr\\n.text\\n\");\n\
             extern const long mine[] __attribute__((visibility(\"hidden\")));\n\
             static int x = 3;\nint *p = &x;\n\
             int main(void) {{ long sum = 0; for (int i = 0; i < {count}; i++) sum += mine[i];\n\
             printf(\"%ld %d\\n\", sum, *p); return 0; }}\n"
        );
        std::fs::write(dir.join("m.c"), source).unwrap();
        for linker in ["-fuse-ld=bfd", "-fuse-ld=lld"] {
            target.link(dir, &bin, &[linker, "-O1", "-fPIE", "-pie", "-Wl,-z,pack-relative-relocs", "m.c", "-o", "m"]);
            assert_eq!(target.run(dir, "m"), format!("{sum} 3\n"), "{linker}");
            let types = section_types(&dir.join("m"));
            assert!(types.contains(&(".relr.dyn".into(), "RELR".into())), "{linker}: {types:?}");
        }
    }
}

const MOVED_WORDS: &str = "static int x = 7;\nint *p = &x, *q = &x;\n\
    int seven(void) { return 7; }\nint same(void) { return p == &x && q == &x; }\n";
const CALLER: &str = "#include <stdio.h>\nint seven(void);\nint same(void);\n\
    int main(void) { printf(\"%d %d\\n\", seven(), same()); return 0; }\n";

/// A SUBALIGN can depend on the size of the packed table. The words of `.data`
/// are at even addresses while the table is empty, and at odd ones once it has
/// a size. The records were counted for the first layout, and the link ended in
/// an internal error. Such words now stay in `.rela.dyn` from the start.
#[test]
fn a_subalign_that_depends_on_the_packed_table_leaves_words_unpacked() {
    use bald_test_support_host_tools::elf_image::Image;
    let target = bald_test_support_drivers::gcc::X86_64;
    if !target.usable() {
        return;
    }
    let dir = &scratch_dir();
    let bin = bald_test_support_drivers::gcc::bald_bin(dir, &["ld.bfd", "ld.lld"]);
    std::fs::write(dir.join("l.c"), MOVED_WORDS).unwrap();
    std::fs::write(dir.join("m.c"), CALLER).unwrap();
    for (subalign, packed) in
        [("SIZEOF(.relr.dyn) > 0 ? 1 : 8", false), ("SIZEOF(.relr.dyn) > 0 ? 8 : 1", false), ("8", true), ("16", true)]
    {
        let script = format!(
            "SECTIONS {{\n . = SIZEOF_HEADERS;\n .gnu.hash : {{ *(.gnu.hash) }}\n .dynsym : {{ *(.dynsym) }}\n\
             .dynstr : {{ *(.dynstr) }}\n .rela.dyn : {{ *(.rela.dyn) }}\n .relr.dyn : {{ *(.relr.dyn) }}\n\
             . = ALIGN(0x1000);\n .text : {{ *(.text .text.*) }}\n . = ALIGN(0x1000);\n .dynamic : {{ *(.dynamic) }}\n\
             .got : {{ *(.got) *(.got.plt) }}\n . = ALIGN(0x1000);\n own = {subalign};\n\
             .data : SUBALIGN({}) {{ BYTE(1) *(.data .data.*) }}\n /DISCARD/ : {{ *(.comment .note* .eh_frame) }}\n}}\n",
            if packed { subalign } else { "own" }
        );
        std::fs::write(dir.join("l.ld"), script).unwrap();
        for linker in ["-fuse-ld=bfd", "-fuse-ld=lld"] {
            let pack = "-Wl,-z,pack-relative-relocs,-T,l.ld";
            target.link(dir, &bin, &[linker, "-fPIC", "-shared", "-nostdlib", pack, "l.c", "-o", "libl.so"]);
            let image = Image::read(&dir.join("libl.so"));
            assert_eq!(image.has(".relr.dyn"), packed, "{linker} {subalign}");
            let syms = image.symbols();
            let rows: Vec<u64> = image.records(".rela.dyn").iter().map(|record| record.offset).collect();
            for word in ["p", "q"] {
                assert_eq!(rows.contains(&syms[word]), !packed, "{linker} {subalign}: {word}");
            }
            target.link(dir, &bin, &[linker, "m.c", "libl.so", "-Wl,-rpath,$ORIGIN", "-o", "m"]);
            assert_eq!(target.run(dir, "m"), "7 1\n", "{linker} {subalign}");
        }
    }
}

/// GNU ld, LLD and Bald fill up a table that got smaller with the word 1. If no
/// address is left, it has only these. The loader does nothing for them, so the
/// two pointers here keep the values from the file.
#[test]
fn a_loader_skips_a_packed_table_of_only_padding() {
    use bald_test_support_host_tools::elf_image::Image;
    let target = bald_test_support_drivers::gcc::X86_64;
    if !target.usable() {
        return;
    }
    let dir = &scratch_dir();
    let bin = bald_test_support_drivers::gcc::bald_bin(dir, &["ld.bfd"]);
    std::fs::write(dir.join("l.c"), MOVED_WORDS).unwrap();
    std::fs::write(dir.join("m.c"), CALLER).unwrap();
    let library = ["-fPIC", "-shared", "-nostdlib", "-Wl,-z,pack-relative-relocs", "l.c", "-o", "libl.so"];
    target.link(dir, &bin, &[&["-fuse-ld=bfd"][..], &library].concat());
    target.link(dir, &bin, &["-fuse-ld=bfd", "m.c", "libl.so", "-Wl,-rpath,$ORIGIN", "-o", "m"]);
    assert_eq!(target.run(dir, "m"), "7 1\n");
    let path = dir.join("libl.so");
    let image = Image::read(&path);
    let table = image.expect(".relr.dyn");
    let (start, size) = (table.offset as usize, table.size as usize);
    assert!(size >= 16);
    let mut bytes = std::fs::read(&path).unwrap();
    for word in bytes[start..start + size].as_chunks_mut::<8>().0 {
        word.copy_from_slice(&1u64.to_le_bytes());
    }
    std::fs::write(&path, bytes).unwrap();
    assert_eq!(target.run(dir, "m"), "7 0\n");
}
