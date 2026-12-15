//! Malformed or unusual ELF inputs from open Mold linker issues
//! (github.com/rui314/mold): Mold crashed on them, Bald must link them or
//! reject them cleanly.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use bald_test_support_drivers::write_fixture;
use std::path::Path;
use std::process::{Command, Output};

use crate::support::word;
use crate::wild_issue_inputs::{assemble, sections};

/// An object whose only STT_SECTION symbol (for `.gone`) has st_shndx
/// SHN_ABS, as `objcopy -R` leaves one. `.rela.ref` names it if
/// `referenced`, otherwise `_start`.
fn absolute_section_symbol_object(dir: &Path, referenced: bool) -> std::path::PathBuf {
    let mut object = assemble(
        dir,
        ".text\n.globl _start\n_start:\nmov $60,%eax\nxor %edi,%edi\nsyscall\n\
         .section .gone,\"a\",@progbits\ngone:\n.quad 1\n\
         .section .ref,\"a\",@progbits\n.quad gone\n",
    );
    let all = sections(&object);
    let (_, _, symtab, size, strtab_index) = all.iter().find(|section| section.1 == 2).cloned().expect("SHT_SYMTAB");
    let strtab = all[strtab_index].2;
    let symbols: Vec<usize> = (symtab..symtab + size).step_by(24).collect();
    let section_symbol = *symbols.iter().find(|&&at| object[at + 4] & 0xf == 3).expect("STT_SECTION .gone");
    let start = symbols
        .iter()
        .position(|&at| {
            let name = strtab + u32::from_le_bytes(object[at..at + 4].try_into().unwrap()) as usize;
            object[name..].starts_with(b"_start\0")
        })
        .expect("_start");
    object[section_symbol + 6..section_symbol + 8].copy_from_slice(&0xfff1u16.to_le_bytes());
    if !referenced {
        let (_, _, rela, _, _) = all.iter().find(|section| section.0 == ".rela.ref").cloned().expect(".rela.ref");
        let info = rela + 8;
        let kind = u64::from_le_bytes(object[info..info + 8].try_into().unwrap()) & 0xffff_ffff;
        let symbol = u64::try_from(start).unwrap();
        object[info..info + 8].copy_from_slice(&(symbol << 32 | kind).to_le_bytes());
    }
    write_fixture(dir.join(if referenced { "absref.o" } else { "abs.o" }), object)
}

/// Bald run as `flavor` (`ld.bfd` or `ld.lld`).
fn bald(flavor: &str) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_bald"));
    command.args(["-flavor", flavor, "--no-fork"]).env("BALD_CACHE", "0");
    command
}

#[track_caller]
fn bald_ok(command: &mut Command) {
    let out = command.output().unwrap();
    assert!(out.status.success(), "{command:?}: {}", String::from_utf8_lossy(&out.stderr));
}

/// Mold #1741 and #1543: a local STT_SECTION symbol in SHN_ABS, which
/// `objcopy -R` leaves behind (glibc's libc_pic.a, Ruby's libruby.o), made
/// Mold panic. GNU ld and LLD take it as an absolute local: normal and `-r`
/// links of such an object succeed, and the outputs run.
#[test]
fn mold_1741_1543_absolute_section_symbol_links() {
    let dir = tempfile::tempdir().unwrap();
    let object = absolute_section_symbol_object(dir.path(), false);
    let (program, partial, relinked) = (dir.path().join("abs"), dir.path().join("abs-r.o"), dir.path().join("abs2"));
    for flavor in ["ld.bfd", "ld.lld"] {
        bald_ok(bald(flavor).args(["-static", "-e", "_start", "-o"]).arg(&program).arg(&object));
        bald_ok(bald(flavor).args(["-r", "-o"]).arg(&partial).arg(&object));
        bald_ok(bald(flavor).args(["-static", "-e", "_start", "-o"]).arg(&relinked).arg(&partial));
        for image in [&program, &relinked] {
            assert_eq!(Command::new(image).status().unwrap().code(), Some(0), "{flavor}: {}", image.display());
        }
    }
}

const PERSONALITIES: [&str; 2] = ["ld.bfd", "ld.lld"];

/// Assemble `source` with `clang --target=<target>`; `None` (after saying
/// so) when clang is missing or cannot target it.
fn assemble_for(dir: &Path, target: &str, source: &str) -> Option<Vec<u8>> {
    let src = write_fixture(dir.join("control.s"), source);
    let object = dir.join("control.o");
    let assembled = Command::new("clang")
        .arg(format!("--target={target}"))
        .arg("-c")
        .arg(&src)
        .arg("-o")
        .arg(&object)
        .output()
        .is_ok_and(|out| out.status.success());
    if !assembled {
        eprintln!("skipping: clang cannot assemble for {target}");
        return None;
    }
    Some(std::fs::read(object).unwrap())
}

/// File offset of the contents of the little-endian ELF section `name`.
fn section_contents(data: &[u8], name: &str) -> usize {
    let wide = data[4] == 2;
    let field = |at: usize, len: usize| word(data, at, len) as usize;
    let (shoff, entsize, count, names_index) = if wide {
        (field(0x28, 8), field(0x3a, 2), field(0x3c, 2), field(0x3e, 2))
    } else {
        (field(0x20, 4), field(0x2e, 2), field(0x30, 2), field(0x32, 2))
    };
    let contents = |index: usize| {
        let at = shoff + index * entsize;
        if wide { field(at + 0x18, 8) } else { field(at + 0x10, 4) }
    };
    let names = contents(names_index);
    (0..count)
        .find(|&index| {
            let start = names + field(shoff + index * entsize, 4);
            data[start..].starts_with(name.as_bytes()) && data[start + name.len()] == 0
        })
        .map(contents)
        .unwrap_or_else(|| panic!("no section {name}"))
}

/// Link `data` as `<name>.o` with Bald under `personality`.
fn link(dir: &Path, personality: &str, name: &str, data: &[u8], args: &[&str]) -> Output {
    let object = write_fixture(dir.join(format!("{name}.o")), data);
    Command::new(env!("CARGO_BIN_EXE_bald"))
        .args(["-flavor", personality, "--no-fork"])
        .args(args)
        .arg(&object)
        .arg("-o")
        .arg(dir.join(format!("{name}.out")))
        .env("BALD_CACHE", "0")
        .env("RUST_BACKTRACE", "0")
        .output()
        .unwrap()
}

#[track_caller]
fn assert_clean_rejection(out: &Output, what: &str) {
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{what}: status={:?}\n{stderr}", out.status);
    assert!(!stderr.contains("panicked"), "{what}: {stderr}");
}

/// The link either succeeds or fails with an ordinary diagnostic. GNU ld
/// and LLD copy `-r` relocations without checking their offsets.
#[track_caller]
fn assert_clean(out: &Output, what: &str) {
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        matches!(out.status.code(), Some(0 | 1)) && !stderr.contains("panicked"),
        "{what}: status={:?}\n{stderr}",
        out.status
    );
}

/// Mold #1775: in `-r` mode, a `.rela.data` relocation naming symbol 65535
/// of a two-entry symbol table panicked with an index out of bounds. The
/// relocatable path must check symbol indices as the final link does
/// (Wild #2990 covers that).
#[test]
fn mold_1775_relocatable_link_checks_relocation_symbol_indices() {
    let dir = tempfile::tempdir().unwrap();
    let Some(control) =
        assemble_for(dir.path(), "x86_64-linux-gnu", ".globl _start\n.text\n_start: ret\n.data\n.quad _start\n")
    else {
        return;
    };
    let info = section_contents(&control, ".rela.data") + 8;
    let kind = word(&control, info, 8) & 0xffff_ffff;
    for personality in PERSONALITIES {
        let out = link(dir.path(), personality, "control", &control, &["-r"]);
        assert!(out.status.success(), "{personality}: {}", String::from_utf8_lossy(&out.stderr));
        for symbol in [0xffffu64, 0xffff_ffff] {
            let mut trigger = control.clone();
            trigger[info..info + 8].copy_from_slice(&(symbol << 32 | kind).to_le_bytes());
            let out = link(dir.path(), personality, "trigger", &trigger, &["-r"]);
            assert_clean_rejection(&out, &format!("{personality} symbol {symbol:#x}"));
            assert!(String::from_utf8_lossy(&out.stderr).contains(&symbol.to_string()), "{out:?}");
        }
    }
}

/// Patch the r_offset of the first Elf32_Rel in `rel` to each of `offsets`
/// and link each patched object with `args` in both personalities: `-r`
/// must stay clean, final links must reject the relocation.
fn check_rel_offsets(dir: &Path, control: &[u8], rel: &str, offsets: &[u32], args: &[&[&str]]) {
    let entry = section_contents(control, rel);
    for personality in PERSONALITIES {
        for &mode in args {
            let out = link(dir, personality, "control", control, mode);
            assert!(out.status.success(), "{personality} {mode:?}: {}", String::from_utf8_lossy(&out.stderr));
        }
        for &offset in offsets {
            let mut trigger = control.to_vec();
            trigger[entry..entry + 4].copy_from_slice(&offset.to_le_bytes());
            for &mode in args {
                let out = link(dir, personality, "trigger", &trigger, mode);
                let what = format!("{personality} {mode:?} r_offset {offset:#x}");
                if mode.contains(&"-r") {
                    assert_clean(&out, &what);
                } else {
                    assert_clean_rejection(&out, &what);
                }
            }
        }
    }
}

/// Mold #1773: an i386 `R_386_32` moved from offset 0 to 1 of a 4-byte
/// section, so its implicit addend runs past the section end, panicked
/// reading the addend in `-r` mode.
#[test]
fn mold_1773_i386_implicit_addend_past_the_section_end() {
    let dir = tempfile::tempdir().unwrap();
    let Some(control) = assemble_for(
        dir.path(),
        "i386-linux-gnu",
        ".section .data.ref,\"aw\"\n.long implicit_target\n\
         .section .data.target,\"aw\"\n.globl implicit_target\nimplicit_target:\n.long 0\n",
    ) else {
        return;
    };
    check_rel_offsets(
        dir.path(),
        &control,
        ".rel.data.ref",
        &[1, 2, 3, 4, 0xffff_fffc],
        // GNU mode links for the host's x86-64 emulation unless told otherwise.
        &[
            &["-m", "elf_i386", "-r"],
            &["-m", "elf_i386", "-shared"],
            &["-m", "elf_i386", "-static", "-e", "implicit_target"],
        ],
    );
}

/// Mold #1772: an ARM `R_ARM_ABS32` whose r_offset was changed to
/// 0xfffffffc panicked reading the implicit addend from its 8-byte
/// `.data` (GNU ld and LLD crash on it too).
#[test]
fn mold_1772_arm_relocation_offset_past_the_section() {
    let dir = tempfile::tempdir().unwrap();
    let Some(control) = assemble_for(
        dir.path(),
        "armv7-linux-gnueabi",
        ".syntax unified\n.text\n.globl _start\n.type _start,%function\n_start:\nbx lr\n\
         .data\n.balign 8\n.globl pointer\npointer:\n.word _start\n.word 0\n",
    ) else {
        return;
    };
    check_rel_offsets(
        dir.path(),
        &control,
        ".rel.data",
        &[0xffff_fffc, 0x1000, 8, 6],
        &[&["-r"], &["-static", "-e", "_start"], &["-shared"]],
    );
}

/// Mold #1741: as above, with a relocation that still names the SHN_ABS
/// section symbol. GNU ld 2.44 links it with `-r` too (writing the
/// relocation against symbol 0, the symbol's value being 0), and the output
/// relinks and runs. LLD 23 crashes on it; Bald must link it in both
/// personalities.
#[test]
fn mold_1741_relocatable_link_of_a_relocation_against_an_absolute_section_symbol() {
    let dir = tempfile::tempdir().unwrap();
    let object = absolute_section_symbol_object(dir.path(), true);
    let (partial, program) = (dir.path().join("absref-r.o"), dir.path().join("absref"));
    for flavor in ["ld.bfd", "ld.lld"] {
        bald_ok(bald(flavor).args(["-r", "-o"]).arg(&partial).arg(&object));
        bald_ok(bald(flavor).args(["-static", "-e", "_start", "-o"]).arg(&program).arg(&partial));
        assert_eq!(Command::new(&program).status().unwrap().code(), Some(0), "{flavor}");
    }
}
