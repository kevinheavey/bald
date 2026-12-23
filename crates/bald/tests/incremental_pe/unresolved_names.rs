//! Edits that add a name nothing defines, or first define a name that the
//! link before resolved without a definition.
use crate::support::{assemble, link_incremental};
use bald_test_support_base::bald_executable;
use bald_test_support_pe::pe::{P, header_field, pe_section_bytes, read_at_rva};
use std::process::Command;

/// A full link refuses an undefined external even when no relocation uses
/// it, as `_fltused` is on a compiler's first floating-point use, so a
/// patch leaves it to one rather than write the image.
#[test]
fn a_new_unused_undefined_name_fails_as_a_full_link_does() {
    let Some(t) = P::with_tools() else { return };
    assemble(&t, "entry", ".text\n.globl entry\nentry: ret\n");
    link_incremental(&t, &["entry.obj"]);
    assemble(&t, "entry", ".text\n.globl entry\nentry: nop\nret\n.globl _fltused\n");
    let symbols = Command::new("llvm-nm").arg(t.path("entry.obj")).output().unwrap();
    assert!(String::from_utf8_lossy(&symbols.stdout).contains("U _fltused"));
    let output = Command::new(bald_executable())
        .args(["--no-fork", "--stats"])
        .args(crate::support::RETAIN_INPUTS)
        .arg("/machine:x64")
        .arg(format!("/out:{}", t.path("app.exe").display()))
        .arg(t.path("entry.obj"))
        .env("BALD_CACHE", t.path("app.cache"))
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success() && stderr.contains("undefined symbol `_fltused`"), "{stderr}");
    assert!(stderr.contains("which the image does not define"), "{stderr}");
}

/// Link `entry` with each of `defs` in turn, and read 4 bytes at `offset`
/// from the address that the image's `.ptr` holds.
fn pointed_at(t: &P, entry: &str, defs: [&str; 2], flag: &str, offset: i64) -> Vec<u8> {
    assemble(t, "entry", &format!(".text\n.globl entry\nentry: ret\n{entry}"));
    let _ = std::fs::remove_dir_all(t.path("app.cache"));
    for source in defs {
        assemble(t, "defs", source);
        let output = Command::new(bald_executable())
            .args(["--no-fork", "--stats"])
            .args(crate::support::RETAIN_INPUTS)
            .args(["/machine:x64", flag])
            .arg(format!("/out:{}", t.path("app.exe").display()))
            .args([t.path("entry.obj"), t.path("defs.obj")])
            .env("BALD_CACHE", t.path("app.cache"))
            .output()
            .unwrap();
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    }
    let image = t.path("app.exe");
    let base = u64::from_str_radix(header_field(&image, "ImageBase").trim_start_matches("0x"), 16).unwrap();
    let pointer = u64::from_le_bytes(pe_section_bytes(&image, b".ptr")[..8].try_into().unwrap());
    assert_ne!(pointer, 0, "{defs:?}");
    read_at_rva(&image, (pointer - base).wrapping_add_signed(offset), 4)
}

/// `/FORCE` leaves an undefined name zero, and no record says who used it.
#[test]
fn a_forced_undefined_name_gets_its_later_definition() {
    let Some(t) = P::with_tools() else { return };
    let defs = [".data\n.long 7\n", ".data\n.long 7\n.globl late\nlate: .long 0x55667788\n"];
    for flag in ["/force", "/force:unresolved"] {
        let found = pointed_at(&t, ".section .ptr,\"dr\"\n.quad late\n", defs, flag, 0);
        assert_eq!(found, 0x5566_7788_u32.to_le_bytes(), "{flag}");
    }
}

/// The linker points `__buildid` at the image's GUID, whoever defines it.
#[test]
fn a_first_build_id_symbol_names_the_guid() {
    let Some(t) = P::with_tools() else { return };
    let plain = ".globl __buildid\n__buildid: .zero 16\n";
    let selectany = format!(".section .data,\"dw\",one_only,__buildid\n{plain}");
    for definition in [plain, &selectany] {
        let defs = |used: &str| format!(".section .ptr,\"dr\"\n.quad {used}\n.data\n.long 7\n.zero 16\n");
        let defs = [defs("0"), defs("__buildid") + definition];
        assert_eq!(pointed_at(&t, "", [&defs[0], &defs[1]], "/build-id", -4), b"RSDS", "{definition}");
    }
}

/// lld-link does not define GNU's `__image_base__`: an edit that first uses
/// it fails as a full link does.
#[test]
fn a_first_use_of_a_gnu_name_fails_under_lld_link() {
    let Some(t) = P::with_tools() else { return };
    let mut outcomes = Vec::new();
    for used in ["0", "__image_base__"] {
        assemble(&t, "entry", &format!(".text\n.globl entry\nentry: ret\n.data\n.quad {used}\n"));
        let output = Command::new(bald_executable())
            .args(["-flavor", "lld-link", "--no-fork", "/incremental", "/nodefaultlib", "/entry:entry"])
            .arg("/subsystem:console")
            .arg(format!("/out:{}", t.path("app.exe").display()))
            .arg(t.path("entry.obj"))
            .env("BALD_CACHE", t.path("app.cache"))
            .output()
            .unwrap();
        outcomes.push((output.status.success(), String::from_utf8_lossy(&output.stderr).into_owned()));
    }
    assert!(outcomes[0].0, "{outcomes:?}");
    assert!(!outcomes[1].0 && outcomes[1].1.contains("undefined symbol `__image_base__`"), "{outcomes:?}");
}

/// A program that scans its data between the bounds bald defines for ld.lld
/// finds the data that a patch adds.
#[test]
fn data_that_grows_stays_between_the_section_bounds() {
    let Some(t) = P::with_tools() else { return };
    let triple = "x86_64-w64-windows-gnu";
    let entry = ".text\n.globl entry\nentry: ret\n.section .ptr,\"dr\"\n.quad __data_start__, __data_end__\n";
    let entry = t.assemble("entry", triple, entry);
    for flavor in ["ld.lld", "ld.bfd"] {
        for count in [1, 2, 30, 3] {
            let source = format!(".data\n.p2align 3\n.rept {count}\n.quad 0x5566778899\n.endr\n");
            let edited = t.assemble("edited", triple, &source);
            let image = t.path("app.exe");
            let output = Command::new(bald_executable())
                .args(["-flavor", flavor, "--no-fork", "--incremental", "-m", "i386pep", "-e", "entry", "-o"])
                .args([&image, &entry, &edited])
                .env("BALD_CACHE", t.path(&format!("{flavor}.cache")))
                .output()
                .unwrap();
            assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
            let base = u64::from_str_radix(header_field(&image, "ImageBase").trim_start_matches("0x"), 16).unwrap();
            let bounds = pe_section_bytes(&image, b".ptr");
            let [start, end] = [0, 8].map(|at| u64::from_le_bytes(bounds[at..at + 8].try_into().unwrap()) - base);
            let data = read_at_rva(&image, start, (end - start) as usize);
            let found = data.as_chunks().0.iter().filter(|&&word| u64::from_le_bytes(word) == 0x55_6677_8899).count();
            assert_eq!(found, count, "{flavor} {count}");
        }
    }
}

/// An import library's member defines `fx` beside `__imp_fx`: an edit that
/// comes to need it clashes with an object's own `fx`, as in a full link.
#[test]
fn an_import_that_an_edit_loads_clashes_with_a_definition() {
    let Some(t) = P::requiring(&["llvm-dlltool"], "llvm-dlltool unavailable") else { return };
    std::fs::write(t.path("x.def"), "LIBRARY x.dll\nEXPORTS\n fx\n").unwrap();
    let mut library = Command::new("llvm-dlltool");
    library.current_dir(t.path("")).args(["-m", "i386:x86-64", "-d", "x.def", "-l", "x.lib"]);
    assert!(library.status().unwrap().success());
    let triple = "x86_64-w64-windows-gnu";
    let entry = t.assemble("entry", triple, ".text\n.globl entry\nentry: ret\n");
    let define = ".text\n.globl fx\nfx: ret\n";
    let import = ".data\n.quad __imp_fx\n";
    for (flavor, options) in [
        ("lld-link", &["/entry:entry", "/subsystem:console", "/nodefaultlib", "/out:app.exe"][..]),
        ("ld.lld", &["-m", "i386pep", "-e", "entry", "-o", "app.exe"]),
        ("ld.bfd", &["-m", "i386pep", "-e", "entry", "-o", "app.exe"]),
    ] {
        for (case, sources) in
            [[(define, ""), (define, import)], [("", import), (define, import)], [("", ""), (define, import)]]
                .into_iter()
                .enumerate()
        {
            let outcomes = sources.map(|(first, second)| {
                let objects = [t.assemble("first", triple, first), t.assemble("second", triple, second)];
                let output = Command::new(bald_executable())
                    .current_dir(t.path(""))
                    .args(["-flavor", flavor, "--no-fork", "--incremental"])
                    .args(options)
                    .arg(&entry)
                    .args(objects)
                    .arg("x.lib")
                    .env("BALD_CACHE", t.path(&format!("{flavor}{case}.cache")))
                    .output()
                    .unwrap();
                (output.status.success(), String::from_utf8_lossy(&output.stderr).into_owned())
            });
            assert!(outcomes[0].0, "{flavor} {case}: {outcomes:?}");
            assert!(!outcomes[1].0 && outcomes[1].1.contains("duplicate symbol: fx"), "{flavor} {case}: {outcomes:?}");
        }
    }
}
