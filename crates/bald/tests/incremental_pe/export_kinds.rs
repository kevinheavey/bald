//! An exported name that moves between code and data: the import library
//! marks a data export, whose users go through its address cell.

use bald_test_support_base::bald_executable;
use bald_test_support_drivers::command_in;
use bald_test_support_pe::pe::{P, stderr};

#[test]
fn an_export_moving_to_code_changes_its_import_library_entry() {
    let Some(t) = P::with_extra_tools(&[]) else { return };
    let filler = ".zero 4096\n";
    for (triple, emulation) in [("x86_64-w64-windows-gnu", "i386pep"), ("i686-w64-windows-gnu", "i386pe")] {
        let prefix = if emulation == "i386pe" { "_" } else { "" };
        let named = |text: String| text.replace('@', prefix);
        let entry = t.assemble("entry.s", triple, &named(format!(".text\n.globl @entry\n@entry: ret\n{filler}")));
        let data = named(".text\nnop\n.data\n.long 1\n.globl @moved\n@moved: .long 2\n".into());
        let typed = ".def @moved; .scl 2; .type 32; .endef\n";
        let code = named(format!("{typed}.text\nnop\n.globl @moved\n@moved: ret\n.data\n.long 1\n"));
        for flavor in ["ld.bfd", "ld.lld"] {
            let cache = t.path(&format!("cache-{emulation}-{flavor}"));
            for (step, source) in [&data, &code, &data].into_iter().enumerate() {
                let edited = t.assemble("edited.s", triple, source);
                let libraries = ["warm", "fresh"].map(|name| {
                    // The library names the DLL, so both links use one name.
                    let directory = t.path(&format!("{name}-{emulation}-{flavor}"));
                    std::fs::create_dir_all(&directory).unwrap();
                    let output = command_in(bald_executable(), &directory)
                        .args(["-flavor", flavor, "--no-fork", "--incremental", "-m", emulation, "-shared"])
                        .args(["-e", &format!("{prefix}entry"), "--out-implib", "app.lib", "-o", "app.dll"])
                        .args([&entry, &edited])
                        .env("BALD_CACHE", if name == "warm" { cache.as_os_str() } else { "0".as_ref() })
                        .output()
                        .unwrap();
                    assert!(output.status.success(), "{}", stderr(&output));
                    std::fs::read(directory.join("app.lib")).unwrap()
                });
                assert!(libraries[0] == libraries[1], "{emulation} {flavor} {step}: the import libraries differ");
            }
        }
    }
}

/// GNU ld's rules mark an export by its symbol's type alone.
#[test]
fn an_export_gaining_a_function_type_changes_its_import_library_entry() {
    let Some(t) = P::with_extra_tools(&[]) else { return };
    let triple = "x86_64-w64-windows-gnu";
    let entry = t.assemble("entry.s", triple, ".text\n.globl entry\nentry: ret\n.zero 4096\n");
    let label = ".text\n.globl moved\nmoved: ret\n";
    let function = format!(".def moved; .scl 2; .type 32; .endef\n{label}");
    let cache = t.path("cache");
    for (step, source) in [label, &function, label, &function].into_iter().enumerate() {
        let edited = t.assemble("edited.s", triple, source);
        let libraries = ["warm", "fresh"].map(|name| {
            let directory = t.path(name);
            std::fs::create_dir_all(&directory).unwrap();
            let output = command_in(bald_executable(), &directory)
                .args(["-flavor", "ld.bfd", "--no-fork", "--incremental", "-m", "i386pep", "-shared"])
                .args(["-e", "entry", "--out-implib", "app.lib", "-o", "app.dll"])
                .args([&entry, &edited])
                .env("BALD_CACHE", if name == "warm" { cache.as_os_str() } else { "0".as_ref() })
                .output()
                .unwrap();
            assert!(output.status.success(), "{}", stderr(&output));
            std::fs::read(directory.join("app.lib")).unwrap()
        });
        assert!(libraries[0] == libraries[1], "{step}: the import libraries differ");
    }
}
