//! The export, symbol-table, weak-reference and unwind cases from pe.exp.

use crate::support::{ARM64, I386, Target, X64, directory, fixtures, setup};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_pe::pe::{
    P, assert_ok, has, header_field, hex, pe_section, pe_section_bytes, read_at_rva, readobj, run, stderr,
};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn exports(image: &Path) -> Vec<(String, u32)> {
    readobj(&["--coff-exports"], image)
        .split("Export {")
        .skip(1)
        .map(|record| {
            let field =
                |name: &str| record.lines().find_map(|line| line.trim_start().strip_prefix(name)).unwrap().trim();
            (field("Name:").to_owned(), field("Ordinal:").parse().unwrap())
        })
        .collect()
}

#[test]
fn exclude_symbols_embedded_and_def() {
    let Some(t) = setup() else { return };
    for (target, arch) in [(I386, "i386"), (X64, "x86_64")] {
        for source in ["embedded", "def"] {
            let input = target.assemble(&t, &format!("exclude-symbols-{source}-{arch}.s"));
            let image = t.path("exclusions.dll");
            run(target
                .link("0", &image)
                .arg("--shared")
                .arg(input)
                .args((source == "def").then(|| fixtures("exclude-symbols-def.def"))));
            assert_eq!(
                exports(&image),
                [("sym1".into(), 1), ("sym3".into(), 2), ("sym5".into(), 3)],
                "{arch} {source}"
            );
        }
    }
}

fn ordinal_objects(t: &P, target: Target) -> (PathBuf, PathBuf) {
    let prefix = target.prefix;
    let export = fs::read_to_string(fixtures("symbols-ordinals-hints-exports.s")).unwrap();
    let import = fs::read_to_string(fixtures("symbols-ordinals-hints-call-imports.s")).unwrap();
    let config = if prefix == "_" { ".set UNDERSCORE, 1\n" } else { "" };
    let pointer = if prefix == "_" { ".long" } else { ".quad" };
    let export = t.cc_target(target.triple, "ordinal-exports.s", &format!("{config}{}", export.replace(".nop", "nop")));
    let import =
        t.cc_target(target.triple, "ordinal-imports.s", &format!("{config}{}", import.replace(".dc.a", pointer)));
    (export, import)
}

/// The ordinals the linker gives the .def file's exports: sym3 is the
/// NONAME @1, and sym4 and sym5, which name none, take the free 3 and 4 in
/// the order the file lists them.
const LINKER_ORDINALS: [(&str, u32); 4] = [("sym1", 2), ("sym2", 5), ("sym4", 3), ("sym5", 4)];

fn ordinal_exports(image: &Path, expected: [(&str, u32); 4]) {
    let (rva, _) = directory(image, 0);
    let table = read_at_rva(image, u64::from(rva), 40);
    let base = Le::get_at::<u32>(&table, 16);
    assert_eq!(base, 1);
    assert_eq!(Le::get_at::<u32>(&table, 20), 5);
    assert_eq!(Le::get_at::<u32>(&table, 24), 4);
    let names = read_at_rva(image, u64::from(Le::get_at::<u32>(&table, 32)), 16);
    let ordinals = read_at_rva(image, u64::from(Le::get_at::<u32>(&table, 36)), 8);
    for (hint, (name, ordinal)) in expected.into_iter().enumerate() {
        let name_rva = Le::get_at::<u32>(&names, hint * 4);
        let bytes = read_at_rva(image, u64::from(name_rva), 5);
        assert_eq!(&bytes[..4], name.as_bytes(), "hint {hint}");
        assert_eq!(bytes[4], 0);
        assert_eq!(u32::from(Le::get_at::<u16>(&ordinals, hint * 2)) + base, ordinal);
    }
}

fn imported(image: &Path) -> Vec<String> {
    let dump = readobj(&["--coff-imports"], image);
    let names: Vec<_> = dump.lines().filter_map(|line| line.trim().strip_prefix("Name: ")).collect();
    assert_eq!(names, ["symbols-ordinals-hints.dll"], "{dump}");
    dump.lines().filter_map(|line| line.trim_start().strip_prefix("Symbol: ")).map(|s| s.trim().to_owned()).collect()
}

fn ordinal_imports(image: &Path) {
    assert_eq!(imported(image), ["sym1 (0)", "sym2 (1)", "(1)", "sym4 (2)", "sym5 (3)"]);
}

#[test]
fn linker_export_and_import_ordinals_and_hints() {
    let Some(t) = setup() else { return };
    for target in [I386, X64, ARM64] {
        let (provider, consumer) = ordinal_objects(&t, target);
        let library = t.path("ld-imports.a");
        let dll = t.path("symbols-ordinals-hints.dll");
        let client = t.path("client.dll");
        run(target
            .link("0", &dll)
            .args(["--shared", "--out-implib"])
            .arg(&library)
            .args([provider, fixtures("symbols-ordinals-hints.def")]));
        ordinal_exports(&dll, LINKER_ORDINALS);
        run(target.link("0", &client).arg("--shared").args([consumer, library]));
        ordinal_imports(&client);
    }
}

#[test]
fn dlltool_export_ordinals_and_hints() {
    let Some(t) = setup() else { return };
    for target in [I386, X64] {
        let Some(dlltool) = target.gnu_tool("dlltool") else { continue };
        let Some(as_program) = target.gnu_tool("as") else { continue };
        let (provider, _) = ordinal_objects(&t, target);
        let export_object = t.path("dlltool-exports.obj");
        let assigned = t.path("dlltool-assigned.def");
        run(Command::new(dlltool)
            .current_dir(t.dir.path())
            .args(["-S", &as_program, "-d"])
            .arg(fixtures("symbols-ordinals-hints.def"))
            .arg("-e")
            .arg(&export_object)
            .arg("-z")
            .arg(&assigned));
        // dlltool fills unnumbered exports in the order its qsort leaves
        // them, which compares ordinals only: glibc's keeps the file order,
        // the Windows CRT's need not. The image carries dlltool's choice.
        let expected = dlltool_ordinals(&assigned);
        let free = [expected[2].1, expected[3].1];
        assert!(free == [3, 4] || free == [4, 3], "{expected:?}");
        assert_eq!([expected[0], expected[1]], [LINKER_ORDINALS[0], LINKER_ORDINALS[1]]);
        let dll = t.path("symbols-ordinals-hints.dll");
        run(target.link("0", &dll).arg("--shared").args([provider, export_object]));
        ordinal_exports(&dll, expected);
    }
}

/// sym1, sym2, sym4 and sym5's ordinals in the .def file dlltool wrote
/// (`name @ ordinal`).
fn dlltool_ordinals(def: &Path) -> [(&'static str, u32); 4] {
    let text = fs::read_to_string(def).unwrap();
    LINKER_ORDINALS.map(|(name, _)| {
        let ordinal = text
            .lines()
            .find_map(|line| line.trim().strip_prefix(name)?.trim_start().strip_prefix('@'))
            .unwrap_or_else(|| panic!("{name} in {text}"));
        (name, ordinal.split_whitespace().next().unwrap().parse().unwrap())
    })
}

#[test]
fn dlltool_import_ordinals_and_hints() {
    let Some(t) = setup() else { return };
    for target in [I386, X64] {
        let Some(dlltool) = target.gnu_tool("dlltool") else { continue };
        let Some(as_program) = target.gnu_tool("as") else { continue };
        let (_, consumer) = ordinal_objects(&t, target);
        let library = t.path("dlltool-imports.a");
        run(Command::new(dlltool)
            .current_dir(t.dir.path())
            .args(["-S", &as_program, "-d"])
            .arg(fixtures("symbols-ordinals-hints.def"))
            .arg("-l")
            .arg(&library));
        let client = t.path("dlltool-client.dll");
        run(target.link("0", &client).arg("--shared").args([&consumer, &library]));
        // A linker copies the hints dlltool stored: name-table positions
        // from binutils 2.42's dlltool, the ordinals from older ones. Where
        // the target's GNU ld is installed, match it on the same library.
        let ld = bald_test_support_pe::pe::mingw_tool(target.triple.split('-').next().unwrap(), "ld");
        if bald_test_support_pe::pe::has(&ld) {
            let reference = t.path("dlltool-client-gnu.dll");
            run(Command::new(&ld)
                .args(["-m", target.emulation, "--shared", "-e", "0", "-o"])
                .arg(&reference)
                .args([&consumer, &library]));
            assert_eq!(imported(&client), imported(&reference), "hints differ from GNU ld's");
        } else {
            ordinal_imports(&client);
        }
    }
}

#[test]
fn export_dynamic_warning() {
    let Some(t) = setup() else { return };
    let input = X64.assemble(&t, "export_dynamic_warning.s");
    let image = t.path("warning.exe");
    for (flags, warn) in [(&["--export-dynamic"][..], true), (&["--export-dynamic", "--no-export-dynamic"][..], false)]
    {
        let output = X64.link("_start", &image).arg(input.as_os_str()).args(flags).output().unwrap();
        assert_ok(&output);
        assert_eq!(stderr(&output).contains("--export-dynamic is not supported for PE targets"), warn);
    }
}

#[test]
fn non_c_aligned_commons() {
    let Some(t) = setup() else { return };
    for target in [I386, X64] {
        let Some(as_program) = target.gnu_tool("as") else { continue };
        let Some(nm) = target.gnu_tool("nm") else { continue };
        let object = t.path("non-c.obj");
        run(Command::new(as_program).arg(fixtures("non-c-lang-syms.s")).arg("-o").arg(&object));
        let image = t.path("non-c.exe");
        run(target.link("0", &image).arg(object));
        let symbols = run(Command::new(nm).args(["-C", "--defined-only"]).arg(image));
        for stem in ["test_equiv.eq.", "test$equiv.eq."] {
            for (suffix, align) in [("1_", 16), ("100", 32), ("_", 64), ("", 128)] {
                let name = format!("{stem}{suffix}");
                let address = symbols
                    .lines()
                    .find_map(|line| {
                        let mut fields = line.split_whitespace();
                        let address = fields.next()?;
                        let kind = fields.next()?;
                        let symbol = fields.next()?;
                        (kind == "B" && (symbol == name || symbol.strip_prefix('_') == Some(name.as_str())))
                            .then(|| u64::from_str_radix(address, 16).unwrap())
                    })
                    .unwrap_or_else(|| panic!("missing BSS symbol {name}: {symbols}"));
                assert_eq!(address % align, 0, "{name} in {}", target.triple);
            }
        }
    }
}

#[test]
fn weak_definition_survives_gc() {
    let Some(t) = setup() else { return };
    let image = t.path("weakdef.exe");
    run(I386.link("_start", &image).arg("--gc-sections").arg(I386.assemble(&t, "weakdef-1.s")));
    let text = pe_section_bytes(&image, b".text");
    let (data_rva, data) = pe_section(&image, b".data");
    assert_eq!(text[3], 0xa1);
    assert_eq!(u64::from(Le::get_at::<u32>(&text, 4)), hex(&header_field(&image, "ImageBase")) + data_rva);
    assert_eq!(Le::get_at::<u32>(&data, 0), 1);
}

#[test]
fn startup_and_swept_symbols() {
    let Some(t) = setup() else { return };
    for (target, startup) in [(I386, "_DllMainCRTStartup@12"), (X64, "DllMainCRTStartup")] {
        let image = t.path("startup.dll");
        let archive = t.path("startup.dll.a");
        let obj = target.assemble(&t, "pr19803.s");
        run(target.link(startup, &image).args(["--shared", "--gc-sections", "--out-implib"]).arg(&archive).arg(obj));
        let dump = readobj(&["--symbols"], &image);
        let symbol = dump
            .split("Symbol {")
            .find(|record| record.lines().any(|line| line.trim() == format!("Name: {startup}")))
            .unwrap_or_else(|| panic!("startup symbol missing: {dump}"));
        assert!(
            symbol.contains("Value: 0")
                && symbol.contains("Section: .text (1)")
                && symbol.contains("StorageClass: External"),
            "{symbol}"
        );
        assert!(!dump.lines().any(|line| line.trim() == "Name: _testval"), "dead local symbol survived GC");
        assert!(exports(&image).iter().all(|(name, _)| !name.contains("testval")));
        assert!(archive.is_file(), "missing import library");
        assert!(!readobj(&["--symbols"], &archive).contains("__imp__testval"));
    }
}

#[test]
fn independent_weak_refptr_slots() {
    let Some(t) = setup() else { return };
    let Some(as_program) = X64.gnu_tool("as") else { return };
    let object = t.path("weak-refptr.obj");
    run(Command::new(as_program).arg(fixtures("pr26659-weak-undef-sym.s")).arg("-o").arg(&object));
    let image = t.path("weak-refptr.exe");
    run(X64.link("0", &image).arg(&object));
    let (rva, text) = pe_section(&image, b".text");
    let mut addresses = Vec::new();
    for offset in [11, 28] {
        assert_eq!(&text[offset..offset + 3], &[0x48, 0x8b, 0x05]); // mov disp32(%rip), %rax
        let disp = Le::get_at::<i32>(&text, offset + 3);
        let address = (rva as i64 + offset as i64 + 7 + i64::from(disp)) as u64;
        assert_eq!(read_at_rva(&image, address, 8), [0; 8]);
        addresses.push(address);
        assert_eq!(&text[offset + 7..offset + 13], &[0x48, 0x85, 0xc0, 0x74, 5, 0xe8]); // test; je over call
    }
    assert_ne!(addresses[0], addresses[1], "the guarded calls must load distinct slots");
}

#[test]
fn cfi_duplicate_comdat_register_rules() {
    let Some(t) = setup() else { return };
    if !has("llvm-dwarfdump") {
        eprintln!("skipping: llvm-dwarfdump is required");
        return;
    }
    for (target, stack, saved, restored_cfa, return_reg, return_name, alignment) in
        [(I386, "ESP", "ESI", "EDI", 8, "EIP", 4), (X64, "RSP", "RBP", "RSP", 32, "XMM15", 8)]
    {
        let Some(as_program) = target.gnu_tool("as") else { continue };
        let inputs = ["cfia.s", "cfib.s"].map(|name| {
            let object = t.path(&format!("{name}.obj"));
            run(Command::new(&as_program).arg(fixtures(name)).arg("-o").arg(&object));
            object
        });
        let image = t.path("cfi.exe");
        run(target.link("_start", &image).args(["--file-align", "1", "--section-align", "1"]).args(inputs));
        let frames = run(Command::new("llvm-dwarfdump").arg("--debug-frame").arg(image));
        assert_eq!(frames.lines().filter(|line| line.trim_end().ends_with(" CIE")).count(), 1, "{frames}");
        assert_eq!(frames.lines().filter(|line| line.contains(" FDE cie=")).count(), 1, "{frames}");
        // llvm-dwarfdump from 19 adds the address the advance reaches ("... to 0x...").
        let advances = frames.lines().filter(|line| {
            let line = line.trim();
            line == "DW_CFA_advance_loc: 4" || line.starts_with("DW_CFA_advance_loc: 4 to ")
        });
        assert_eq!(advances.count(), 2, "{frames}");
        for rule in [
            format!("Data alignment factor: -{alignment}"),
            format!("Return address column: {return_reg}"),
            format!("DW_CFA_def_cfa: {stack} +{alignment}"),
            format!("DW_CFA_offset: {return_name} -{alignment}"),
            "DW_CFA_def_cfa_offset: +16".into(),
            format!("DW_CFA_offset: {saved} -16"),
            format!("DW_CFA_def_cfa: {restored_cfa} +8"),
            format!("DW_CFA_restore: {saved}"),
        ] {
            assert!(frames.contains(&rule), "missing {rule:?}: {frames}");
        }
    }
}
