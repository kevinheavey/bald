#![cfg(target_os = "linux")]
//! `--orphan-handling=error|warn` applies to a `-r -T` link too: GNU ld
//! 2.44 names the input sections the script does not place; LLD 23 also
//! its own `.note.GNU-stack`. Neither reports the symbol and section-name
//! tables (gold PR 21682).

use bald_test_support_base::bald_bfd_executable;
use bald_test_support_drivers::uncached_in;
use std::process::Command;

#[test]
fn relocatable_script_reports_orphans() {
    let dir = std::env::temp_dir().join(format!("bald-r-orphans-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("x.s"), ".text\nret\n.section .foo,\"a\"\n.byte 1\n").unwrap();
    std::fs::write(dir.join("a.lds"), "SECTIONS { .text : { *(.text) } }\n").unwrap();
    assert!(Command::new("as").current_dir(&dir).args(["x.s", "-o", "x.o"]).status().unwrap().success());
    let link = |personality: &str, handling: &str| {
        let output = uncached_in(bald_bfd_executable(), &dir)
            .args(["-flavor", bald_test_support_drivers::elf_flavor(personality), "-r", "-T", "a.lds"])
            .arg(format!("--orphan-handling={handling}"))
            .args(["x.o", "-o", "out.o"])
            .output()
            .unwrap();
        (output.status.success(), String::from_utf8_lossy(&output.stderr).into_owned())
    };
    let (ok, stderr) = link("gnu", "error");
    assert!(!ok && stderr.contains("`.foo'") && stderr.contains("`.data'"), "{stderr}");
    assert!(!stderr.contains("`.got'") && !stderr.contains("`.symtab'"), "{stderr}");
    let (ok, stderr) = link("lld", "warn");
    assert!(ok && stderr.contains("`.foo'") && stderr.contains("`.note.GNU-stack'"), "{stderr}");
    assert!(!stderr.contains("`.symtab'") && !stderr.contains("`.comment'"), "{stderr}");
    assert!(link("lld", "place").0);
}

/// The `.note.GNU-stack` a partial link makes (always for LLD, on `-z
/// [no]execstack` for GNU ld) is an input like any other: a script that
/// discards it leaves it out of the output and out of the orphan report.
/// GNU ld matches it as a section of the first input file.
#[test]
fn relocatable_script_can_discard_the_made_stack_note() {
    let dir = std::env::temp_dir().join(format!("bald-r-stack-note-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("x.s"), ".text\nret\n").unwrap();
    // Naming the tables lets ld.lld itself accept these scripts.
    let base = ".text : { *(.text) } .data : { *(.data) } .bss : { *(.bss) } \
        .symtab : { *(.symtab) } .strtab : { *(.strtab) } .shstrtab : { *(.shstrtab) }";
    std::fs::write(dir.join("discard.lds"), format!("SECTIONS {{ {base} /DISCARD/ : {{ *(.note.*) }} }}\n")).unwrap();
    std::fs::write(dir.join("file.lds"), format!("SECTIONS {{ {base} /DISCARD/ : {{ x.o(.note.GNU-stack) }} }}\n"))
        .unwrap();
    std::fs::write(dir.join("text.lds"), format!("SECTIONS {{ {base} }}\n")).unwrap();
    assert!(Command::new("as").current_dir(&dir).args(["x.s", "-o", "x.o"]).status().unwrap().success());
    let link = |personality: &str, script: &str, extra: &[&str]| {
        let _ = std::fs::remove_file(dir.join("out.o"));
        let output = uncached_in(bald_bfd_executable(), &dir)
            .args(["-flavor", bald_test_support_drivers::elf_flavor(personality), "-r", "-T", script])
            .args(["--orphan-handling=error"])
            .args(extra)
            .args(["x.o", "-o", "out.o"])
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
        if !output.status.success() {
            return (false, false, stderr);
        }
        let sections = Command::new("readelf").args(["-SW"]).arg(dir.join("out.o")).output().unwrap();
        (true, String::from_utf8_lossy(&sections.stdout).contains(".note.GNU-stack"), stderr)
    };
    for (personality, extra) in
        [("lld", &[][..]), ("gnu", &["-z", "noexecstack"][..]), ("gnu", &["-z", "execstack"][..])]
    {
        let (ok, note, stderr) = link(personality, "discard.lds", extra);
        assert!(ok && !note, "{personality} {extra:?}: {stderr}");
    }
    // GNU's note comes from the first input file; LLD's from `<internal>`.
    let (ok, note, stderr) = link("gnu", "file.lds", &["-z", "noexecstack"]);
    assert!(ok && !note, "{stderr}");
    let (ok, _, stderr) = link("lld", "file.lds", &[]);
    assert!(!ok && stderr.contains("`.note.GNU-stack'"), "{stderr}");
    let (ok, _, stderr) = link("gnu", "text.lds", &["-z", "execstack"]);
    assert!(!ok && stderr.contains("`.note.GNU-stack'"), "{stderr}");
    let _ = std::fs::remove_dir_all(&dir);
}
