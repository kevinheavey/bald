#![cfg(target_os = "linux")]

use bald_test_support_base::elf_tools::{readelf_stdout, tools_available};
use bald_test_support_drivers::{CheckedCommand, write_fixture};
use bald_test_support_elf::elf_harness::bald_ld;
use std::process::Command;

/// GNU ld 2.44 leaves SH-4 REL32 data imports to the loader even in a PIE.
/// A copy would change the relocation place and cannot preserve protected data.
#[test]
fn sh4_imported_data_rel32_stays_at_the_word() {
    let assembler = "sh4-linux-gnu-as";
    if !tools_available(&[assembler, "readelf"]) {
        return;
    }
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let assemble = |name: &str, source: &str| {
        let input = write_fixture(dir.join(format!("{name}.s")), source);
        Command::new(assembler).input_output(input, dir.join(name)).checked_output();
    };
    let link = || {
        let mut cmd = bald_ld();
        cmd.current_dir(dir).args(["--no-fork", "-m", "shlelf_linux"]);
        cmd
    };
    let image = dir.join("image");
    for visibility in ["", ".protected item"] {
        assemble(
            "provider.o",
            &format!(".data\n.globl item\n.type item,@object\n.size item,8\n{visibility}\nitem: .long 1,42\n"),
        );
        link().args(["-shared", "provider.o", "-o", "lib.so"]).checked_output();
        for section in [".data", ".rodata"] {
            assemble(
                "client.o",
                &format!(".text\n.globl _start\n_start: nop\n.section {section}\n.long 0\nslot: .long item+4-.\n"),
            );
            for mode in ["-pie", "-shared"] {
                let client = || {
                    let mut cmd = link();
                    cmd.args([mode, "client.o", "lib.so", "-o", "image"]);
                    cmd
                };
                client().checked_output();
                let symbols = readelf_stdout(&["-Ws"], &image);
                let slot =
                    symbols.lines().find(|line| line.ends_with(" slot")).unwrap().split_whitespace().nth(1).unwrap();
                let relocs = readelf_stdout(&["-Wr"], &image);
                assert!(
                    relocs.lines().any(|line| {
                        line.split_whitespace().next() == Some(slot)
                            && line.contains("R_SH_REL32")
                            && line.ends_with("item + 4")
                    }),
                    "{mode} {visibility} {section}: {relocs}"
                );
                let readonly = section == ".rodata";
                assert_eq!(readelf_stdout(&["-Wd"], &image).contains("TEXTREL"), readonly);
                let out = client().args(["-z", "text"]).output().unwrap();
                assert_eq!(out.status.success(), !readonly, "{out:?}");
                if readonly {
                    assert!(String::from_utf8_lossy(&out.stderr).contains("R_SH_REL32"), "{out:?}");
                }
            }
        }
    }
}
