#![cfg(target_os = "linux")]
//! Damage that GNU ld 2.44 and LLD 23 report, and that once linked silently.
use bald_elf64_view::Elf64View;
use bald_test_support_base::bald_executable;
use bald_test_support_base::elf_core::{TestDir, output_ok};
use bald_test_support_base::elf_tools::{available, clang_object};
use bald_test_support_drivers::uncached;
use std::path::Path;
use std::process::{Command, Output};

const START: &str = ".globl _start\n_start: ret\n";

fn link(t: &TestDir, flavor: &str, args: &[&str], inputs: &[&Path]) -> Output {
    uncached(bald_executable())
        .args(["-flavor", flavor])
        .args(args)
        .args(inputs)
        .arg("-o")
        .arg(t.path("out"))
        .output()
        .unwrap()
}

fn refused(out: &Output, what: &str) {
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && stderr.contains(what), "{what}: {stderr}");
}

/// LLD: "relocation section (index 5) has invalid sh_info (4)"; GNU ld:
/// "file not recognized". Bald dropped the section's relocations.
#[test]
fn relocations_for_a_null_symbol_or_string_table_are_refused() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let object = t.obj("r.s", &format!("{START}.data\n.quad _start\n"), &[]);
    let original = std::fs::read(&object).unwrap();
    let view = Elf64View::parse(&original).unwrap();
    let header = |name: &[u8]| {
        let index = view.sections().position(|s| view.section_name(s) == Some(name)).unwrap();
        (index as u32, view.section_table_offset() + index * 64)
    };
    let (_, rela) = header(b".rela.data");
    let (_, data) = header(b".data");
    let mut cases: Vec<Vec<u8>> = [&b".symtab"[..], b".strtab", b".shstrtab"]
        .into_iter()
        .filter(|&name| view.sections().any(|s| view.section_name(s) == Some(name)))
        .map(|name| {
            let mut bytes = original.clone();
            bytes[rela + 44..rela + 48].copy_from_slice(&header(name).0.to_le_bytes());
            bytes
        })
        .collect();
    let mut null = original.clone();
    null[data + 4..data + 8].fill(0);
    cases.push(null);
    for bytes in cases {
        std::fs::write(&object, bytes).unwrap();
        for flavor in ["ld.bfd", "ld.lld"] {
            for args in [&[][..], &["-r"]] {
                refused(&link(&t, flavor, args, &[&object]), "relocation section names invalid target section");
            }
        }
    }
}

/// GNU ld: "un: invalid needed version 9"; LLD: "version need index 9 for
/// symbol un is out of bounds".
#[test]
fn a_library_reference_with_an_unknown_version_index_is_refused() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let start = t.obj("start.s", START, &[]);
    let provider = t.obj("provider.s", ".globl un\n.type un,@function\nun: ret\n", &[]);
    let user = t.obj("user.s", ".globl f\nf: jmp un@PLT\n", &[]);
    let script = t.write("v.map", "V1 { un; };\n");
    let (needed, library) = (t.path("libun.so"), t.path("libf.so"));
    output_ok(
        Command::new("ld").arg("-shared").arg("--version-script").arg(&script).arg(&provider).arg("-o").arg(&needed),
        "provider",
    );
    output_ok(Command::new("ld").arg("-shared").arg(&user).arg(&needed).arg("-o").arg(&library), "library");
    let mut bytes = std::fs::read(&library).unwrap();
    for flavor in ["ld.bfd", "ld.lld"] {
        let out = link(&t, flavor, &[], &[&start, &library, &needed]);
        assert!(out.status.success(), "{flavor}: {}", String::from_utf8_lossy(&out.stderr));
    }
    let view = Elf64View::parse(&bytes).unwrap();
    let versions = view.sections().find(|s| view.section_name(*s) == Some(b".gnu.version")).unwrap();
    let range = versions.file_range(bytes.len()).unwrap();
    let needs = view.sections().find(|s| view.section_name(*s) == Some(b".gnu.version_r")).unwrap();
    let needs = needs.file_range(bytes.len()).unwrap();
    let mut patched = 0;
    for entry in bytes[range].as_chunks_mut::<2>().0 {
        if *entry == [2, 0] {
            entry[0] = 9;
            patched += 1;
        }
    }
    assert_eq!(patched, 1, "only un is versioned");
    // LLD accepts an index without a need below one that has a need.
    let mut gap = bytes.clone();
    assert_eq!(gap[needs.start + 22..needs.start + 24], [2, 0], "vna_other of V1");
    gap[needs.start + 22] = 12;
    std::fs::write(&library, gap).unwrap();
    let out = link(&t, "ld.lld", &["-shared"], &[&start, &library, &needed]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    refused(&link(&t, "ld.lld", &[], &[&start, &library, &needed]), "un@");
    refused(&link(&t, "ld.bfd", &["-shared"], &[&start, &library, &needed]), "with no version need");
    std::fs::write(&library, bytes).unwrap();
    for flavor in ["ld.bfd", "ld.lld"] {
        refused(
            &link(&t, flavor, &[], &[&start, &library, &needed]),
            "undefined `un` uses version index 9 with no version need",
        );
    }
}

/// LLD refuses a GNU property note that ends early ("data is too short",
/// "program property is too short", "FEATURE_1_AND entry is too short"),
/// where GNU ld warns or ignores the end. Both accept, or only GNU ld warns
/// about, a complete property of an unexpected size.
#[test]
fn lld_refuses_truncated_property_notes_on_every_target() {
    bald_test_support_host_tools::skip_unless!(available("clang"));
    let t = TestDir::new();
    for (target, emulation, kind) in [
        ("x86_64-linux-gnu", "elf_x86_64", 0xc000_0002u32),
        ("aarch64-linux-gnu", "aarch64linux", 0xc000_0000),
        ("riscv64-linux-gnu", "elf64lriscv", 0xc000_0000),
    ] {
        let good = format!(".long 4, 16, 5, 0x554e47, {kind}, 4, 3, 0\n");
        let first = |size: u32, rest: &str| format!(".long 4, {size}, 5, 0x554e47, {kind}, {rest}\n");
        for (note, error) in [
            (good.clone(), None),
            (format!("{good}.long 0\n"), Some("note at 0x20 is too short")),
            (format!("{good}.long 4, 16\n"), Some("note at 0x20 is too short")),
            (first(64, "4, 3, 0"), Some("note at 0x0 is too short")),
            (first(8, "4"), Some("corrupt GNU_PROPERTY_TYPE (5)")),
            (first(16, "64, 3, 0"), Some("datasz: 0x40")),
            (first(16, "2, 3, 0"), Some("datasz: 0x2")),
        ] {
            let source =
                format!(".globl _start\n_start: nop\n.section .note.gnu.property,\"a\",%note\n.p2align 3\n{note}");
            let object = clang_object(&t.path("p.s"), &source, &["-target", target]);
            let lld = link(&t, "ld.lld", &["-m", emulation], &[&object]);
            match error {
                Some(error) => refused(&lld, error),
                None => assert!(lld.status.success(), "{target}: {}", String::from_utf8_lossy(&lld.stderr)),
            }
            let gnu = link(&t, "ld.bfd", &["-m", emulation], &[&object]);
            assert!(gnu.status.success(), "{target} {note}: {}", String::from_utf8_lossy(&gnu.stderr));
        }
    }
    // A wide FEATURE_1_AND, and a short 0xc0000000, which is another property on x86.
    for property in ["0xc0000002, 8, 3, 0", "0xc0000000, 3, 3, 0"] {
        let source = format!(
            ".globl _start\n_start: nop\n.section .note.gnu.property,\"a\",%note\n.p2align 3\n\
             .long 4, 16, 5, 0x554e47, {property}\n"
        );
        let object = clang_object(&t.path("accepted.s"), &source, &["-target", "x86_64-linux-gnu"]);
        let lld = link(&t, "ld.lld", &["-m", "elf_x86_64"], &[&object]);
        assert!(lld.status.success(), "{property}: {}", String::from_utf8_lossy(&lld.stderr));
    }
}

/// LLD: "invalid sh_link index: 99"; GNU ld: "file not recognized", also with
/// -r. GNU mode placed such a section as if it followed no other.
#[test]
fn a_section_ordered_after_a_missing_one_is_refused() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let object = t.obj("o.s", &format!("{START}.section .foo,\"ao\",@progbits,.text\n.quad 1\n"), &[]);
    let original = std::fs::read(&object).unwrap();
    let view = Elf64View::parse(&original).unwrap();
    let count = view.section_count();
    let index = view.sections().position(|s| view.section_name(s) == Some(&b".foo"[..])).unwrap();
    let field = view.section_table_offset() + index * 64 + 40;
    for flavor in ["ld.bfd", "ld.lld"] {
        for args in [&[][..], &["-r"], &["--gc-sections"]] {
            assert!(link(&t, flavor, args, &[&object]).status.success());
            for target in [count as u32, 99, u32::MAX] {
                let mut bytes = original.clone();
                bytes[field..field + 4].copy_from_slice(&target.to_le_bytes());
                let damaged = t.write("damaged.o", &bytes);
                let out = link(&t, flavor, args, &[&damaged]);
                refused(&out, &format!("SHF_LINK_ORDER section has invalid sh_link {target}"));
            }
        }
    }
}
