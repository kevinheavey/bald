//! The section and relocation cases from pe.exp.

use crate::support::{ARM64, I386, Target, X64, directory, fixtures, setup};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_pe::pe::{P, header_field, hex, pe_section, pe_section_bytes, read_at_rva, readobj, run};
use std::fs;
use std::path::Path;
use std::process::Command;

fn section_names(dump: &str) -> Vec<&str> {
    dump.lines()
        .filter_map(|line| line.trim().strip_prefix("Name: "))
        .map(|line| line.split_once(" (").unwrap().0)
        .collect()
}

fn assert_secrel_fields(data: &[u8], target: Target) {
    for (group, extra) in [0, 0, 0, 0x20].into_iter().enumerate() {
        for (field, offset) in [4, 13, 22, 31].into_iter().enumerate() {
            assert_eq!(
                Le::get_at::<u32>(data, 36 + 32 * group + 5 * field),
                offset + extra,
                "{} group {group}, field {field}",
                target.triple
            );
        }
    }
}

fn assert_secidx_fields(data: &[u8], sections: &str) {
    let names = section_names(sections);
    let index = |name| u16::try_from(names.iter().position(|&n| n == name).unwrap() + 1).unwrap();
    let expected = [index(".text"), index(".data"), index(".rdata")];
    for (group, number) in expected.into_iter().enumerate() {
        for field in 0..4 {
            assert_eq!(Le::get_at::<u16>(data, 36 + 24 * group + 3 * field), number);
        }
        assert_eq!(Le::get_at::<u16>(data, 108 + 3 * group), number);
    }
}

#[test]
fn section_relative_and_section_index() {
    let Some(t) = setup() else { return };
    for target in [I386, X64, ARM64] {
        let disabled = (target != ARM64).then_some("--disable-reloc-section");
        for directive in ["secrel", "secidx"] {
            let inputs =
                [target.assemble(&t, &format!("{directive}1.s")), target.assemble(&t, &format!("{directive}2.s"))];
            for auto_import in [true, false] {
                for reloc_section in [disabled, Some("--enable-reloc-section")] {
                    let image = t.path("section-rel.exe");
                    let mut link = target.link("0", &image);
                    if !auto_import {
                        link.arg("--disable-auto-import");
                    }
                    run(link.args(reloc_section).args(&inputs));
                    assert_eq!(directory(&image, 5), (0, 0), "{directive} must not add base relocations");
                    let data = pe_section_bytes(&image, b".data");
                    if directive == "secrel" {
                        assert_secrel_fields(&data, target);
                    } else {
                        let sections = readobj(&["--sections"], &image);
                        assert_secidx_fields(&data, &sections);
                    }
                }
            }
        }
    }
}

#[test]
#[ignore = "Bald refuses --disable-reloc-section for ARM64"]
fn arm64_disable_reloc_section() {
    let Some(t) = setup() else { return };
    for directive in ["secrel", "secidx"] {
        let inputs = [ARM64.assemble(&t, &format!("{directive}1.s")), ARM64.assemble(&t, &format!("{directive}2.s"))];
        let image = t.path("arm64-no-reloc.exe");
        run(ARM64.link("0", &image).arg("--disable-reloc-section").args(inputs));
        assert_eq!(directory(&image, 5), (0, 0));
        let data = pe_section_bytes(&image, b".data");
        if directive == "secrel" {
            assert_secrel_fields(&data, ARM64);
        } else {
            let sections = readobj(&["--sections"], &image);
            assert_secidx_fields(&data, &sections);
        }
    }
}

fn empty_export_and_tls(t: &P, target: Target, tls_size: u32) {
    let empty = target.assemble(t, "exports.s");
    let image = t.path("exports.dll");
    run(target.link("0", &image).arg(empty));
    assert_eq!(directory(&image, 0), (0, 0));

    let tls = target.assemble(t, "tlssec.s");
    let image = t.path("tlssec.dll");
    run(target.link("_start", &image).arg(tls));
    let (rva, size) = directory(&image, 9);
    assert_eq!(size, tls_size, "{}", target.triple);
    let (tls_rva, _) = pe_section(&image, b".tls");
    assert_eq!(u64::from(rva), tls_rva);
    assert_eq!(rva % 0x1000, 0);
    if target == X64 {
        assert_eq!(rva, 0x4000);
    }
    let payload = read_at_rva(&image, tls_rva, tls_size as usize);
    assert_eq!(Le::get_at::<u32>(&payload, 0), 1);
    // GNU ld leaves this field as the input has it. Bald adds the alignment of
    // the data, here IMAGE_SCN_ALIGN_1BYTES, as LLD does. Without it Windows
    // can put a thread's copy of overaligned data at a bad address.
    let characteristics = if tls_size == 24 { 6 } else { 10 };
    assert_eq!(Le::get_at::<u32>(&payload, tls_size as usize - 4), characteristics | 0x0010_0000);
}

#[test]
fn empty_export_table_and_tls_directory() {
    let Some(t) = setup() else { return };
    for (target, tls_size) in [(I386, 24), (X64, 40)] {
        empty_export_and_tls(&t, target, tls_size);
    }
}

#[test]
#[ignore = "Bald does not support the ARM WinCE COFF emulation"]
fn arm_wince_sections_and_directories() {
    let Some(t) = setup() else { return };
    let target = Target { triple: "armv7-pc-windows-msvc", emulation: "arm_wince_pe", prefix: "" };
    let inputs = [target.assemble(&t, "secrel1.s"), target.assemble(&t, "secrel2.s")];
    for option in [Some("--disable-reloc-section"), None] {
        let image = t.path("wince.exe");
        run(target.link("0", &image).args(option).args(&inputs));
        assert_eq!(directory(&image, 5), (0, 0));
        let data = pe_section_bytes(&image, b".data");
        assert_secrel_fields(&data, target);
    }
    empty_export_and_tls(&t, target, 24);
}

fn assert_arm64_words(image: &Path, snapshot: &str) {
    let (rva, text) = pe_section(image, b".text");
    let base = hex(&header_field(image, "ImageBase"));
    let words = fs::read_to_string(fixtures(snapshot)).unwrap();
    for line in words.lines() {
        let Some((address, rest)) = line.trim_start().split_once(":\t") else { continue };
        let address = u64::from_str_radix(address, 16).unwrap();
        let word = u32::from_str_radix(rest.split_whitespace().next().unwrap(), 16).unwrap();
        // The last GNU instruction in the smoke snapshot is file padding.
        let offset = usize::try_from(address - base - rva).unwrap();
        if offset == text.len() && word == 0 && snapshot == "pe-aarch64.d" {
            continue;
        }
        assert_eq!(Le::get_at::<u32>(&text, offset), word, "{snapshot} at {address:#x}");
    }
}

#[test]
fn arm64_default_layout() {
    let Some(t) = setup() else { return };
    let image = t.path("arm64.exe");
    run(ARM64.link("0", &image).arg(ARM64.assemble(&t, "pe-aarch64.s")));
    assert_eq!(hex(&header_field(&image, "ImageBase")), 0x1_4000_0000);
    assert_eq!(pe_section(&image, b".text").0, 0x1000);
    assert_arm64_words(&image, "pe-aarch64.d");
}

#[test]
fn arm64_relocation_matrix() {
    let Some(t) = setup() else { return };
    // The fixture's `.text - 4` addends need an assembler that writes a
    // PC-relative fixup with a section-symbol offset (LLVM 18's refuses).
    let probe = t.path("text-offset-probe.s");
    fs::write(&probe, ".text\nbl .text - 4\n").unwrap();
    let assembled = bald_test_support_pe::pe::assembler(ARM64.triple)
        .arg("-o")
        .arg(t.path("text-offset-probe.obj"))
        .arg(&probe)
        .output()
        .is_ok_and(|output| output.status.success());
    if !assembled {
        eprintln!("skipping: this assembler refuses `bl .text - 4` for ARM64 COFF");
        return;
    }
    let image = t.path("arm64-relocs.exe");
    // GNU ARM64 GAS treats both .word and .long as 32-bit here.
    let source = fs::read_to_string(fixtures("aarch64a.s")).unwrap();
    let source = source
        .replace(".word ", ".long ")
        .replace("b bar + 4", "b bar")
        .replace("b bar - 4", "b bar")
        .replace("bl bar + 4", "bl bar")
        .replace("bl bar - 4", "bl bar");
    let a = t.cc_target(ARM64.triple, "aarch64a.s", &source);
    // LLVM's COFF assembler refuses symbolic BRANCH26 addends. Set the
    // immediate in the existing relocation fields as GNU as would.
    let mut object = fs::read(&a).unwrap();
    assert_eq!(&object[20..25], b".text");
    let raw = Le::get_at::<u32>(&object, 40) as usize;
    for (offset, opcode, immediate) in [
        (0xe0, 0x1400_0000, 1),
        (0xe4, 0x1400_0000, 0x03ff_ffff),
        (0xf8, 0x9400_0000, 1),
        (0xfc, 0x9400_0000, 0x03ff_ffff),
    ] {
        assert_eq!(Le::get_at::<u32>(&object, raw + offset), opcode);
        Le::put_at::<u32>(&mut object, raw + offset, opcode | immediate);
    }
    fs::write(&a, object).unwrap();
    let b = ARM64.assemble(&t, "aarch64b.s");
    run(ARM64.link("0", &image).args(["--image-base", "0x1000"]).args([a, b]));
    assert_arm64_words(&image, "aarch64.d");
}

#[test]
fn image_size_script() {
    let Some(t) = setup() else { return };
    for target in [I386, X64] {
        let image = t.path("size.exe");
        run(target
            .link("_start", &image)
            .arg("-T")
            .arg(fixtures("image_size.t"))
            .arg(target.assemble(&t, "image_size.s")));
        assert_eq!(pe_section(&image, b".text"), (0x1000, vec![1]));
        assert_eq!(pe_section(&image, b".data"), (0x3000, vec![2]));
        let size = header_field(&image, "SizeOfImage").parse::<u32>().unwrap();
        assert_eq!(size, 0x4000, "{}", target.triple);
        assert_eq!(directory(&image, 1), (0, 0));
    }
}

#[test]
fn scripted_import_directories() {
    let Some(t) = setup() else { return };
    let input = X64.assemble(&t, "image_size.s");
    let image = t.path("scripted-import.exe");
    let insert = t.path("insert.ld");
    fs::write(&insert, "SECTIONS { .absent : { *(.absent) } } INSERT AFTER .text;").unwrap();
    for script in [None, Some(&insert)] {
        let mut link = X64.link("_start", &image);
        if let Some(script) = script {
            link.arg("-T").arg(script);
        }
        run(link.arg(&input));
        let (rva, size) = directory(&image, 1);
        assert_ne!(rva, 0);
        assert_eq!(size, 24);
        assert_eq!(read_at_rva(&image, u64::from(rva), size as usize), [0; 24]);
    }

    let own = t.path("own-idata.ld");
    let replacement = fs::read_to_string(fixtures("image_size.t")).unwrap();
    fs::write(
        &own,
        replacement.replace("/DISCARD/", ".idata : { LONG(0) LONG(0) LONG(0) LONG(0) LONG(0) }\n  /DISCARD/"),
    )
    .unwrap();
    run(X64.link("_start", &image).arg("-T").arg(own).arg(input));
    let (rva, size) = directory(&image, 1);
    assert_eq!(size, 20);
    assert_eq!(read_at_rva(&image, u64::from(rva), size as usize), [0; 20]);

    let provider = t.assemble("provider", X64.triple, ".text\n.globl api\napi: ret\n");
    let dll = t.path("provider.dll");
    run(X64.link("0", &dll).args(["--shared", "--export-all-symbols"]).arg(provider));
    let consumer = t.assemble("consumer", X64.triple, ".text\n.globl _start\n_start: ret\n.data\n.quad __imp_api\n");
    run(X64.link("_start", &image).arg("-T").arg(fixtures("image_size.t")).args([consumer, dll]));
    let imports = readobj(&["--coff-imports"], &image);
    assert!(imports.contains("Name: provider.dll") && imports.contains("Symbol: api"), "{imports}");
}

#[test]
fn long_section_names_in_images() {
    let Some(t) = setup() else { return };
    for target in [I386, X64, ARM64] {
        let input = target.assemble(&t, "longsecn.s");
        for (option, data, rodata) in [
            (None, ".data.ve", ".rodata."),
            (Some("--disable-long-section-names"), ".data.ve", ".rodata."),
            (Some("--enable-long-section-names"), ".data.very.long.section", ".rodata.very.long.section"),
        ] {
            let image = t.path("longnames.exe");
            run(target.link("_start", &image).args(option).arg(&input));
            let dump = readobj(&["--sections"], &image);
            let names = section_names(&dump);
            for name in [".text", ".data", ".rodata", data, rodata] {
                assert!(names.contains(&name), "{} {option:?}: {names:?}", target.triple);
            }
            assert!(!names.iter().any(|name| name.contains('$') || name.starts_with(".text.")), "{names:?}");
        }
    }
}

#[test]
#[ignore = "Bald does not support relocatable PE/COFF output"]
fn long_section_names_in_relocatable_objects() {
    let Some(t) = setup() else { return };
    let input = X64.assemble(&t, "longsecn.s");
    for option in [None, Some("--disable-long-section-names"), Some("--enable-long-section-names")] {
        let output = t.path("longnames.obj");
        run(X64.link("0", &output).arg("-r").args(option).arg(&input));
        let dump = readobj(&["--sections"], &output);
        let names = section_names(&dump);
        let expected = [
            ".text.very.long.section.name",
            ".data$1",
            ".rodata$1",
            ".data$123",
            ".rodata$123",
            ".data$123456789",
            ".rodata$123456789",
            ".data.very.long.section",
            ".rodata.very.long.section",
            ".data.very.long.section$1",
            ".rodata.very.long.section$1",
            ".data.very.long.section$1234",
            ".rodata.very.long.section$1234",
        ];
        let names: Vec<_> = names.into_iter().filter(|name| !matches!(*name, ".bss" | ".text" | ".data")).collect();
        let truncate = option == Some("--disable-long-section-names");
        assert_eq!(names, expected.map(|name| if truncate { &name[..name.len().min(8)] } else { name }));
    }
}

fn orphan_layout(exact_gnu_layout: bool) {
    let Some(t) = setup() else { return };
    for target in [I386, X64] {
        let Some(assembler) = target.gnu_tool("as") else { continue };
        for no_underscore in [false, true] {
            if no_underscore && target == I386 && !exact_gnu_layout {
                continue;
            }
            let image = t.path("orphan.exe");
            let first = if no_underscore { "orphana_nu.s" } else { "orphana.s" };
            let objects = [first, "orphanb.s", "orphand.s", "orphane.s"].map(|name| {
                let object = t.path(&format!("{name}.obj"));
                run(Command::new(&assembler).arg(fixtures(name)).arg("-o").arg(&object));
                object
            });
            run(target
                .link("0", &image)
                .args(["--file-align", "1", "--section-align", "1"])
                .args(no_underscore.then_some("--no-leading-underscore"))
                .args(objects));
            let dump = readobj(&["--sections"], &image);
            let names = section_names(&dump);
            if exact_gnu_layout {
                let first = names.iter().position(|&n| n == ".foo").unwrap();
                assert_eq!(
                    names.get(first..first + 4),
                    Some([".foo", ".rdata", ".foo", ".idata"].as_slice()),
                    "{dump}"
                );
                for section in dump.split("Section {").filter(|block| block.contains("Name: .foo ")) {
                    assert!(section.contains("VirtualSize: 0x20"), "{section}");
                }
            } else {
                assert_eq!(names, [".foo", ".rdata", ".idata"], "{dump}");
                let words = [0u32, 1, 0, 4].into_iter().flat_map(|word| [word; 4]);
                let expected: Vec<_> = words.flat_map(u32::to_le_bytes).collect();
                assert_eq!(pe_section_bytes(&image, b".foo"), expected);
            }
        }
    }
}

#[test]
fn mixed_flag_orphan_contents() {
    orphan_layout(false);
}

#[test]
#[ignore = "Bald coalesces the initialized and uninitialized .foo orphans"]
fn mixed_flag_orphans_gnu_layout() {
    orphan_layout(true);
}

#[test]
fn base_relocation_block() {
    let Some(t) = setup() else { return };
    let source = fs::read_to_string(fixtures("reloc.s")).unwrap();
    for (target, width, kind) in [(I386, 4u16, 3u16), (X64, 8, 10), (ARM64, 8, 10)] {
        let directive = if width == 4 { ".long" } else { ".quad" };
        let input = t.cc_target(target.triple, "base-reloc.s", &source.replace(".dc.a", directive));
        let image = t.path("base-reloc.exe");
        run(target.link("_start", &image).arg("--enable-reloc-section").arg(input));
        let (rva, size) = directory(&image, 5);
        assert_eq!(size, 16, "{}", target.triple);
        let block = read_at_rva(&image, u64::from(rva), size as usize);
        assert_eq!(u64::from(Le::get_at::<u32>(&block, 0)), pe_section(&image, b".data").0);
        assert_eq!(Le::get_at::<u32>(&block, 4), 16);
        let entries = [0, width, width * 8].map(|offset| (kind << 12) | offset);
        assert_eq!(
            [8, 10, 12, 14].map(|at| Le::get_at::<u16>(&block, at)),
            [entries[0], entries[1], entries[2], 0],
            "{}",
            target.triple
        );
    }
}
