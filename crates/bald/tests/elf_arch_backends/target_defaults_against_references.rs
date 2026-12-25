//! Per-target defaults compared with LLD and GNU ld: the PowerPC64 `.toc`
//! placement and output ABI, the i386 image base, ARM float-ABI checks and
//! code padding.

use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_host_tools::works;
use bald_test_support_lld::Flavor;
use std::path::PathBuf;

/// Overwrite `bytes` at `offset` of the file `name`.
fn patch(t: &AsmLinks, name: &str, offset: usize, bytes: &[u8]) {
    let mut data = std::fs::read(t.path(name)).unwrap();
    data[offset..offset + bytes.len()].copy_from_slice(bytes);
    std::fs::write(t.path(name), data).unwrap();
}

/// The first `LOAD` segment's virtual address.
fn first_load(t: &AsmLinks) -> u64 {
    let headers = t.readelf("-lW");
    let line = headers.lines().find(|line| line.trim_start().starts_with("LOAD")).unwrap();
    u64::from_str_radix(line.split_whitespace().nth(2).unwrap().trim_start_matches("0x"), 16).unwrap()
}

#[test]
fn lld_places_the_ppc64_toc_after_the_got() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], false) else { return };
    let obj = t.obj_for(
        "toc",
        "powerpc64le-linux-gnu",
        &[],
        ".text\n.globl _start\n.type _start,@function\n_start: blr\n.data\n.quad .TOC.\n.section .toc,\"aw\",@progbits\n.quad _start\n",
    );
    for linker in t.lld_pair(Flavor::LdLld) {
        t.link_ok(&linker, &[&obj]);
        let headers = t.readelf("-SW");
        let names: Vec<&str> = headers
            .lines()
            .filter_map(|line| {
                let fields: Vec<&str> = line.split_once(']')?.1.split_whitespace().collect();
                (fields.get(1) == Some(&"PROGBITS")).then_some(fields[0])
            })
            .collect();
        let got = names.iter().position(|name| *name == ".got").unwrap();
        assert_eq!(names[got + 1], ".toc", "{}: {names:?}", linker.display());
    }
}

#[test]
fn lld_writes_the_elfv2_abi_for_a_neutral_ppc64_input() {
    let Some(t) = AsmLinks::ready(&["clang"], false) else { return };
    let obj = t.obj_for("ppc64", "powerpc64-linux-gnu", &[], ".text\n.globl _start\n_start: blr\n");
    patch(&t, &obj, 48, &[0; 4]);
    for linker in t.lld_pair(Flavor::LdLld) {
        t.link_ok(&linker, &[&obj]);
        let output = std::fs::read(t.path("out")).unwrap();
        assert_eq!(u32::from_be_bytes(output[48..52].try_into().unwrap()) & 3, 2, "{}", linker.display());
    }
}

#[test]
fn i386_image_bases_follow_each_personality() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], false) else { return };
    let obj = t.obj_for("i386", "i386-linux-gnu", &[], ".text\n.globl _start\n_start: ret\n");
    for linker in t.lld_pair(Flavor::LdLld) {
        t.link_ok(&linker, &[&obj]);
        assert_eq!(first_load(&t), 0x400000, "{}", linker.display());
        t.link_ok(&linker, &[&obj, "--image-base=0x500000"]);
        assert_eq!(first_load(&t), 0x500000, "{}", linker.display());
    }
    t.link_ok(&t.bald("ld.bfd"), &["-m", "elf_i386", &obj]);
    assert_eq!(first_load(&t), 0x8048000);
}

/// GNU accepts these bare assembly inputs despite their header flags.
#[test]
fn lld_checks_arm_float_abi_flags_only_against_a_vfp_tag() {
    let Some(t) = AsmLinks::ready(&["clang"], false) else { return };
    for (name, target, flags) in
        [("hard", "armv7-linux-gnueabihf", 0x05000400u32), ("soft", "armv7-linux-gnueabi", 0x05000200)]
    {
        let obj = t.obj_for(name, target, &[], &format!(".text\n.globl {name}\n{name}: bx lr\n"));
        patch(&t, &obj, 36, &flags.to_le_bytes());
    }
    for linker in t.lld_pair(Flavor::LdLld) {
        t.link_ok(&linker, &["-e", "hard", "hard.o", "soft.o"]);
    }
    for (name, tag) in [("tag_hard", 1), ("tag_soft", 0)] {
        let source = format!(".eabi_attribute 28, {tag}\n.text\n.globl {name}\n{name}: bx lr\n");
        let obj = t.obj_for(name, "armv7-linux-gnueabi", &[], &source);
        patch(&t, &obj, 36, &(if tag == 1 { 0x05000400u32 } else { 0x05000200 }).to_le_bytes());
    }
    for linker in t.lld_pair(Flavor::LdLld) {
        assert_eq!(t.link(&linker, &["-e", "tag_hard", "tag_hard.o", "tag_soft.o"]).status.code(), Some(1));
    }
    let gnu = ["arm-linux-gnueabihf-ld", "arm-linux-gnueabi-ld"].into_iter().find(|ld| works(ld, &["--version"]));
    for linker in gnu.map(PathBuf::from).into_iter().chain([t.bald("ld.bfd")]) {
        t.link_ok(&linker, &["-e", "hard", "hard.o", "soft.o"]);
    }
}

fn padding_obj(t: &AsmLinks, target: &str) -> String {
    let instruction = if target.starts_with("aarch64") { "nop" } else { ".byte 0x90" };
    t.write("s.ld", "SECTIONS { . = 0x400000; .text : { *(.text) . = ALIGN(32); *(.text.extra) } }");
    t.obj_for(
        "padding",
        target,
        &[],
        &format!(".text\n.globl _start\n_start: {instruction}\n.section .text.extra,\"ax\",@progbits\n{instruction}\n"),
    )
}

/// GNU ld's own scripts pad with no-ops, which code can fall through; zero is
/// an undefined instruction. A script that gives no fill gets zeros from GNU
/// ld, but the same no-ops from bald: nothing depends on those bytes but code
/// that runs into them.
#[test]
fn aarch64_code_padding_is_no_ops() {
    let Some(t) = AsmLinks::ready(&["clang", "llvm-objcopy"], false) else { return };
    let scripted = padding_obj(&t, "aarch64-linux-gnu");
    let first = t.obj_for("first", "aarch64-linux-gnu", &[], ".text\n.globl _start\n_start: nop\n");
    let aligned = t.obj_for("aligned", "aarch64-linux-gnu", &[], ".text\n.balign 32\nnop\n");
    let no_ops = 0xd503_201f_u32.to_le_bytes().repeat(7);
    let gnu = works("aarch64-linux-gnu-ld", &["--version"]).then(|| PathBuf::from("aarch64-linux-gnu-ld"));
    for linker in gnu.into_iter().chain([t.bald("ld.bfd")]) {
        t.link_ok(&linker, &[&first, &aligned]);
        assert_eq!(t.dump(".text")[4..32], no_ops, "{}", linker.display());
    }
    t.link_ok(&t.bald("ld.bfd"), &[&scripted, "-T", "s.ld"]);
    assert_eq!(t.dump(".text")[4..32], no_ops);
}

#[test]
fn lld_pads_x86_64_code_with_traps() {
    let Some(t) = AsmLinks::ready(&["clang", "llvm-objcopy"], false) else { return };
    let obj = padding_obj(&t, "x86_64-linux-gnu");
    for linker in t.lld_pair(Flavor::LdLld) {
        t.link_ok(&linker, &[&obj, "-T", "s.ld"]);
        assert_eq!(t.dump(".text")[1..32], [0xcc; 31], "{}", linker.display());
    }
    t.link_ok(&t.bald("ld.bfd"), &[&obj, "-T", "s.ld"]);
    assert_ne!(t.dump(".text")[1..32], [0xcc; 31]);
    let lld = t.bald("ld.lld");
    let mut grow = String::new();
    for count in [8, 16] {
        grow = t.obj(
            "grow",
            &format!(
                ".section .text.start,\"ax\",@progbits\n.globl _start\n.type _start,@function\n_start:\n.rept {count}\nnop\n.endr\nret\n.size _start,.-_start\n\
                 .section .text.other,\"ax\",@progbits\n.p2align 6\n.globl other\n.type other,@function\nother: ret\n.size other,.-other\n"
            ),
        );
        t.link_to_ok(&lld, "out", &["--incremental", "--stats", &grow], true);
    }
    let warm = std::fs::read(t.path("out")).unwrap();
    assert!(warm == t.link_to_ok(&lld, "out", &["--incremental", &grow], false), "warm output differs from fresh");
}

#[test]
fn script_page_constants_are_the_targets() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], false) else { return };
    t.write(
        "pages.ld",
        "SECTIONS { max = CONSTANT(MAXPAGESIZE); common = CONSTANT(COMMONPAGESIZE); .text : { *(.text) } }\n",
    );
    for (target, max, common) in [("sparc64-linux-gnu", 0x10_0000, 0x2000), ("loongarch64-linux-gnu", 0x1_0000, 0x4000)]
    {
        let obj = t.obj_for("pages", target, &[], ".text\n.globl _start\n_start: nop\n");
        for linker in t.lld_pair(Flavor::LdLld).into_iter().chain([t.bald("ld.bfd")]) {
            t.link_ok(&linker, &["-T", "pages.ld", &obj]);
            let symbols = t.readelf("-sW");
            for (name, value) in [("max", max), ("common", common)] {
                let line = symbols.lines().find(|line| line.ends_with(&format!(" {name}"))).unwrap();
                let read = u64::from_str_radix(line.split_whitespace().nth(1).unwrap(), 16).unwrap();
                assert_eq!(read, value, "{target} {name}: {}", linker.display());
            }
            // An option still sets it.
            t.link_ok(&linker, &["-T", "pages.ld", "-z", "common-page-size=0x1000", &obj]);
            assert!(t.readelf("-sW").lines().any(|line| line.ends_with(" common") && line.contains("00001000 ")));
        }
    }
}

#[test]
fn sparc64_segments_are_aligned_to_its_largest_page() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], false) else { return };
    let obj = t.obj_for("pages", "sparc64-linux-gnu", &[], ".text\n.globl _start\n_start: nop\n.data\n.quad 1\n");
    for linker in t.lld_pair(Flavor::LdLld).into_iter().chain([t.bald("ld.bfd")]) {
        t.link_ok(&linker, &[&obj]);
        let headers = t.readelf("-lW");
        let loads: Vec<&str> = headers.lines().filter(|line| line.trim_start().starts_with("LOAD")).collect();
        assert!(!loads.is_empty() && loads.iter().all(|line| line.ends_with(" 0x100000")), "{headers}");
        // The file holds no page-sized gaps.
        assert!(std::fs::metadata(t.path("out")).unwrap().len() < 0x1_0000, "{}", linker.display());
    }
}

#[test]
fn bare_metal_emulations_map_headers_for_a_dynamic_link() {
    // GNU ld's `aarch64elf` leaves the headers out of a static image only: a
    // program that uses a shared library needs its PT_PHDR.
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], false) else { return };
    let library = t.obj_for("lib", "aarch64-linux-gnu", &[], ".text\n.globl f\n.type f,%function\nf: ret\n");
    let main = t.obj_for("main", "aarch64-linux-gnu", &[], ".text\n.globl _start\n_start: bl f\n");
    let bald = t.bald("ld.bfd");
    t.link_ok(&bald, &["-shared", "-soname", "libf.so", &library]);
    std::fs::rename(t.path("out"), t.path("libf.so")).unwrap();
    t.link_ok(&bald, &["-m", "aarch64elf", &main, "libf.so"]);
    let headers = t.readelf("-lW");
    assert!(headers.lines().any(|line| line.trim_start().starts_with("PHDR")), "{headers}");
}
