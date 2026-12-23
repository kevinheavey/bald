#![cfg(target_os = "linux")]
//! The loader moves `_end`, `_edata` and the other bounds with the image, so
//! each names a section in `.dynsym` wherever options put it, as in GNU ld 2.44.

use bald_test_support_base::elf_core::elf_x86_64_host;
use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_host_tools::elf_image::Image;
use bald_test_support_host_tools::{gnu_ld, have};

/// Section index column of each named dynamic symbol.
fn dynamic_sections(t: &AsmLinks, names: &[&str]) -> Vec<String> {
    let table = std::process::Command::new("readelf").args(["-W", "--dyn-syms"]).arg(t.path("out")).output().unwrap();
    let table = String::from_utf8(table.stdout).unwrap();
    let row = |name: &str| {
        table
            .lines()
            .map(|line| line.split_whitespace().collect::<Vec<_>>())
            .find(|row| row.len() == 8 && row[7] == name)
            .unwrap_or_else(|| panic!("no {name} in {table}"))[6]
            .to_string()
    };
    names.iter().map(|name| row(name)).collect()
}

#[test]
fn image_bounds_of_a_shared_library_are_never_absolute() {
    bald_test_support_host_tools::skip_unless!(
        elf_x86_64_host() && have(&["as", "readelf"]) && gnu_ld().is_file(),
        "skipping: needs as, readelf and GNU ld 2.44 on an x86-64 Linux ELF host"
    );
    let t = AsmLinks::new();
    let bounds = ".quad _end, end, _edata, edata, __bss_start\n";
    t.write("data.s", &format!(".text\nret\n.section mysec,\"aw\"\n.long 1\n.data\n{bounds}.bss\n.zero 60\n"));
    t.write(
        "large.s",
        &format!(".section mysec,\"aw\"\n.long 1\n.data\n{bounds}.section .ldata,\"awl\",@progbits\n.long 1\n"),
    );
    // RELRO's end padding separates `_edata` from the last section before it.
    t.write("relro.s", &format!(".text\nret\n.section .data.rel.ro,\"aw\"\n{bounds}"));
    t.write("relro_bss.s", &format!(".text\nret\n.section .data.rel.ro,\"aw\"\n{bounds}.bss\n.balign 64\n.zero 4\n"));
    for name in ["data", "large", "relro", "relro_bss"] {
        t.tool("as", &[&format!("{name}.s"), "-o", &format!("{name}.o")]);
    }
    for (object, options) in [
        ("data.o", &["-Tldata-segment=0x9000000"][..]),
        ("data.o", &["-Tldata-segment=0x9000000", "-Tbss=0xa000000"]),
        ("large.o", &["-Tldata-segment=0x9000000"]),
        ("large.o", &["--section-start=mysec=0x600000"]),
        ("relro.o", &[]),
        ("relro_bss.o", &[]),
        ("relro_bss.o", &["-Tdata=0x500000"]),
    ] {
        for linker in [gnu_ld(), t.bald("ld.bfd")] {
            t.link_ok(&linker, &[&["-shared", object][..], options].concat());
            let sections = dynamic_sections(&t, &["_end", "end", "_edata", "edata", "__bss_start"]);
            assert!(
                sections.iter().all(|section| section.parse::<u32>().is_ok()),
                "{object} {options:?} {}: {sections:?}",
                linker.display()
            );
        }
    }
}

/// Without a script of their own for `-n` and `-N`, shared libraries get the
/// executables' one, which defines the array bounds.
#[test]
fn magic_shared_libraries_define_their_array_bounds() {
    bald_test_support_host_tools::skip_unless!(
        elf_x86_64_host() && have(&["as", "readelf"]) && gnu_ld().is_file(),
        "skipping: needs as, readelf and GNU ld 2.44 on an x86-64 Linux ELF host"
    );
    let t = AsmLinks::new();
    t.write(
        "m.s",
        ".text\nf: ret\n.section .init_array,\"aw\",@init_array\n.quad f\n.data\n\
         .quad __init_array_start, __init_array_end\n",
    );
    t.tool("as", &["m.s", "-o", "m.o"]);
    for (mode, defined) in [(&["-n"][..], true), (&["-N"], true), (&[], false)] {
        for linker in [gnu_ld(), t.bald("ld.bfd")] {
            t.link_ok(&linker, &[&["-shared", "m.o"][..], mode].concat());
            let relocations = std::process::Command::new("readelf").arg("-rW").arg(t.path("out")).output().unwrap();
            let relocations = String::from_utf8(relocations.stdout).unwrap();
            let relative = relocations.matches("R_X86_64_RELATIVE").count();
            assert_eq!(
                (relative, relocations.contains("__init_array_start")),
                if defined { (3, false) } else { (1, true) },
                "{mode:?} {}: {relocations}",
                linker.display()
            );
        }
    }
}

/// Another module that reads an alias of LLD's header symbols gets the image
/// base only if the alias has a section.
#[test]
fn lld_aliases_of_the_headers_move_with_the_image() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host() && have(&["as", "readelf"]), "needs as and readelf");
    let t = AsmLinks::new();
    t.write("m.s", ".data\n.quad __ehdr_start\n");
    t.tool("as", &["m.s", "-o", "m.o"]);
    t.link_ok(
        &t.bald("ld.lld"),
        &[
            "-shared",
            "m.o",
            "--defsym=a=__ehdr_start",
            "--defsym=b=__executable_start",
            "--defsym=c=__dso_handle",
            "--defsym=d=a",
            "--defsym=e=0",
        ],
    );
    assert_eq!(dynamic_sections(&t, &["a", "b", "c", "d", "e"]), ["1", "1", "1", "1", "ABS"]);
    t.link_ok(&t.bald("ld.lld"), &["-shared", "m.o", "--defsym=a=__ehdr_start", "--defsym=b=__dso_handle"]);
    assert_eq!(dynamic_sections(&t, &["a", "b"]), ["1", "1"]);
}

/// `-Tbss` places an empty `.bss` ahead of everything in LLD's layout. The
/// image still ends after its last section.
#[test]
fn lld_end_follows_the_last_section_when_an_empty_bss_is_placed() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host() && have(&["as", "readelf"]), "needs as and readelf");
    let t = AsmLinks::new();
    t.write("m.s", ".globl d\n.data\nd: .quad _end\n");
    t.tool("as", &["m.s", "-o", "m.o"]);
    t.link_ok(&t.bald("ld.lld"), &["-shared", "m.o", "-Tbss=0x3000000"]);
    let image = Image::read(&t.path("out"));
    assert!(image.symbol("_end") >= image.symbol("d") + 8);
    assert_ne!(dynamic_sections(&t, &["_end"]), ["ABS"]);
}
