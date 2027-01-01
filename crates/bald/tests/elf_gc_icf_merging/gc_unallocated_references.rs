#![cfg(target_os = "linux")]
//! Under --gc-sections, lld and GNU ld keep an unresolved weak name in
//! `.symtab` only for a reference from loaded code or data. A relocation in
//! a debug (or another unallocated) section alone does not keep it, unless
//! --emit-relocs copies that relocation into the output.

use bald_test_support_drivers::CheckedCommand;
use std::path::Path;
use std::process::Command;

use bald_test_support_base::bald_as;
use bald_test_support_base::elf_core::TestDir;

const SOURCE: &str = r#"
    .text
    .globl _start
_start:
    call text_ref@PLT
    ret
    .weak text_ref
    .weak debug_only
    .weak note_only
    .section .debug_info,"",@progbits
    .quad debug_only
    .section .mynote,"",@progbits
    .quad note_only
"#;

fn symtab_names(file: &Path) -> Vec<String> {
    let out = Command::new("readelf").args(["-sW"]).arg(file).checked_output();
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    let symtab = text.split("Symbol table '.symtab'").nth(1).unwrap_or_default();
    symtab.lines().filter_map(|line| line.split_whitespace().nth(7)).map(str::to_owned).collect()
}

fn link(dir: &Path, personality: &str, extra: &[&str]) -> Vec<String> {
    let linker = bald_as(dir, personality);
    let output = dir.join(format!("{personality}{}.out", extra.join("")));
    let status = Command::new(&linker)
        .args(["--gc-sections", "-pie"])
        .args(extra)
        .input_output(dir.join("input.o"), &output)
        .status()
        .expect("run bald");
    assert!(status.success(), "{personality} link failed");
    symtab_names(&output)
}

#[test]
fn gc_sections_drops_names_only_unallocated_sections_reference() {
    let Some(tmp) = TestDir::requiring(&["as", "readelf"], "as or readelf is not available") else {
        return;
    };
    let dir = tmp.dir.path().to_path_buf();
    std::fs::write(dir.join("input.s"), SOURCE).expect("write source");
    let status = Command::new("as").input_output(dir.join("input.s"), dir.join("input.o")).status().expect("run as");
    assert!(status.success(), "as failed");
    for personality in ["ld.lld", "bald"] {
        let names = link(&dir, personality, &[]);
        assert!(names.iter().any(|name| name == "text_ref"), "{personality}: {names:?}");
        assert!(!names.iter().any(|name| name == "debug_only" || name == "note_only"), "{personality}: {names:?}");
    }
    // lld keeps them when the unallocated relocations are emitted too.
    let names = link(&dir, "ld.lld", &["--emit-relocs"]);
    for name in ["text_ref", "debug_only", "note_only"] {
        assert!(names.iter().any(|kept| kept == name), "--emit-relocs: {names:?}");
    }
    std::fs::remove_dir_all(&dir).ok();
}

/// GNU ld drops an unallocated section that refers to dropped code, and every
/// unallocated section that refers to a dropped one. bald dropped only the
/// first, then refused the reference to it.
#[test]
fn gc_sections_drops_chains_of_unallocated_sections() {
    let Some(tmp) = TestDir::requiring(&["as", "readelf"], "as or readelf is not available") else {
        return;
    };
    let dir = tmp.dir.path();
    let source = r#"
    .globl _start
_start: ret
    .section .text.dead,"ax",@progbits
dead: ret
    .section .last,"",@progbits
    .quad .middle
    .section .middle,"",@progbits
    .quad .first
    .quad _start
    .section .first,"",@progbits
    .quad dead
    .section .other,"",@progbits
    .quad _start
"#;
    std::fs::write(dir.join("chain.s"), source).expect("write source");
    let status = Command::new("as").input_output(dir.join("chain.s"), dir.join("chain.o")).status().expect("run as");
    assert!(status.success(), "as failed");
    let linker = bald_as(dir, "ld");
    for extra in [&[][..], &["-r", "-e", "_start"]] {
        let output = dir.join("chain.out");
        Command::new(&linker)
            .arg("--gc-sections")
            .args(extra)
            .input_output(dir.join("chain.o"), &output)
            .checked_output();
        let sections = Command::new("readelf").args(["-SW"]).arg(&output).checked_output();
        let sections = String::from_utf8_lossy(&sections.stdout);
        assert!(sections.contains(" .other "), "{extra:?}: {sections}");
        for name in [" .first ", " .middle ", " .last "] {
            assert!(!sections.contains(name), "{extra:?}: {sections}");
        }
    }
}

/// Code that only an unallocated section refers to, which refers to the
/// next such section, and so on, lives with the first; a chain from a dead
/// function goes, up to its last section, which refers to nothing.
#[test]
fn gc_sections_keeps_long_chains_through_unallocated_sections() {
    let Some(tmp) = TestDir::requiring(&["as", "ld.bfd", "readelf"], "GNU binutils is not available") else {
        return;
    };
    let dir = tmp.dir.path();
    let links = 30;
    let mut source = ".globl _start\n.section .text._start,\"ax\"\n_start: .quad live0\n".to_owned();
    for chain in ["live", "dead"] {
        source += &format!(".section .text.{chain},\"ax\"\n.quad {chain}0\n");
        for at in 0..links {
            let next = at + 1;
            // Every third section refers to another unallocated one first.
            let to = if at % 3 == 0 {
                source +=
                    &format!(".section .{chain}_note{at},\"\",@progbits\n{chain}_note{at}: .quad {chain}_code{next}\n");
                format!("{chain}_note{at}")
            } else {
                format!("{chain}_code{next}")
            };
            source += &format!(
                ".section .{chain}_meta{at},\"\",@progbits\n{chain}{at}: .quad {to}\n\
                 .section .text.{chain}{next},\"ax\"\n{chain}_code{next}: .quad {chain}{next}\n"
            );
        }
        source += &format!(".section .{chain}_meta{links},\"\",@progbits\n{chain}{links}: .quad 0\n");
    }
    std::fs::write(dir.join("chain.s"), source).expect("write source");
    Command::new("as").input_output(dir.join("chain.s"), dir.join("chain.o")).checked_output();
    let sections = |linker: &Path, name: &str| {
        let output = dir.join(name);
        Command::new(linker).arg("--gc-sections").input_output(dir.join("chain.o"), &output).checked_output();
        let listing = Command::new("readelf").arg("-SW").arg(&output).checked_output();
        let text = String::from_utf8_lossy(&listing.stdout).into_owned();
        let mut names: Vec<_> =
            (text.split_whitespace()).filter(|word| word.contains("_meta") || word.contains("_note")).collect();
        names.sort_unstable();
        names.join(" ")
    };
    let kept = sections(&bald_as(dir, "ld"), "bald.out");
    assert_eq!(kept, sections(Path::new("ld.bfd"), "gnu.out"));
    assert!(kept.contains(&format!(".live_meta{links}")) && !kept.contains(".dead_meta0"), "{kept}");
}
