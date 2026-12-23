//! The labels at the runtime pseudo-relocation table's end follow the table
//! as edits add and remove auto-imported references.

use crate::support::pdb_publics;
use bald_test_support_base::bald_executable;
use bald_test_support_drivers::command_in;
use bald_test_support_pe::pe::{P, run, stderr};

#[test]
fn the_pseudo_relocation_labels_follow_the_table() {
    let Some(t) = P::with_extra_tools(&["llvm-dlltool", "llvm-nm", "llvm-pdbutil"]) else { return };
    let triple = "i686-w64-windows-gnu";
    std::fs::write(t.path("dll.def"), "LIBRARY dll.dll\nEXPORTS\nvalue DATA\n").unwrap();
    run(command_in("llvm-dlltool", t.path("")).args(["-m", "i386", "-d", "dll.def", "-l", "dll.lib"]));
    let entry = t.assemble(
        "entry.s",
        triple,
        ".text\n.globl _entry, __pei386_runtime_relocator\n_entry:\n__pei386_runtime_relocator: ret\n\
         .data\n.long ___RUNTIME_PSEUDO_RELOC_LIST__, ___RUNTIME_PSEUDO_RELOC_LIST_END__\n",
    );
    for pdb in [false, true] {
        let mut patches = 0;
        for count in [1, 2, 4, 1] {
            let source = format!(".data\n.long {count}\n.long __imp__value\n{}", ".long _value\n".repeat(count));
            let edited = t.assemble("edited.s", triple, &source);
            let labels = ["warm", "fresh"].map(|name| {
                let image = format!("{name}.exe");
                let output = command_in(bald_executable(), t.path(""))
                    .args([
                        "-flavor",
                        "ld.lld",
                        "--no-fork",
                        "--stats",
                        "--incremental",
                        "-m",
                        "i386pe",
                        "-e",
                        "_entry",
                    ])
                    .args(pdb.then(|| format!("--pdb={name}.pdb")))
                    .args(["-o", &image])
                    .args([&entry, &edited, &t.path("dll.lib")])
                    .env("BALD_CACHE", if name == "warm" { t.path(&format!("cache-{pdb}")) } else { "0".into() })
                    .output()
                    .unwrap();
                assert!(output.status.success(), "{}", stderr(&output));
                patches += usize::from(name == "warm" && stderr(&output).contains("patch-link"));
                let symbols = command_in("llvm-nm", t.path("")).arg(&image).output().unwrap().stdout;
                let symbols = String::from_utf8(symbols).unwrap();
                let mut labels: Vec<_> =
                    symbols.lines().filter(|line| line.contains("PSEUDO_RELOC_LIST")).map(str::to_owned).collect();
                labels.sort_unstable();
                labels
            });
            assert_eq!(labels[0], labels[1], "pdb={pdb} {count}");
            if pdb {
                let publics = pdb_publics(&t).map(|mut names| {
                    names.retain(|name, _| name.contains("PSEUDO_RELOC_LIST"));
                    names
                });
                assert!(!publics[1].is_empty());
                assert_eq!(publics[0], publics[1], "pdb={pdb} {count}");
            }
        }
        assert!(patches > 0, "pdb={pdb}: no link was a patch");
    }
}
