#![cfg(all(target_os = "linux", target_arch = "x86_64", not(kani)))]
#![forbid(unsafe_code)]

use bald_validate_elf::{Elf, ReadError, Rela, Section, parse, parse_pie};
use bald_validate_pie::{Mode, check};
use bald_validate_mapping as mapping;
use std::fs;
use std::process::Command;

fn link(mode: Mode, pointers: &str) -> (Vec<u8>, Vec<u8>) {
    let dir = tempfile::tempdir().unwrap();
    let source = format!(
        ".globl _start\n.text\n_start: lea table(%rip), %rax\nret\n.data\n.balign 8\ntable:\n{pointers}\n\
         .section .note.GNU-stack,\"\",@progbits\n"
    );
    fs::write(dir.path().join("input.s"), source).unwrap();
    let run = |cmd: &mut Command| {
        let result = cmd.current_dir(dir.path()).output().unwrap();
        assert!(result.status.success(), "{cmd:?}: {result:?}");
    };
    run(Command::new("as").args(["--64", "-o", "input.o", "input.s"]));
    let mut ld = if let Some(path) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") {
        let mut bald = Command::new(fs::canonicalize(path).unwrap());
        bald.args(["--no-fork", "--threads=1", "--no-incremental"]);
        if mode == Mode::Relr {
            bald.arg("--pack-dyn-relocs=relr");
        }
        bald
    } else {
        let mut bfd = Command::new("ld.bfd");
        bfd.args(["--no-dynamic-linker", "-z", "separate-code"]);
        if mode == Mode::Relr {
            bfd.args(["-z", "pack-relative-relocs"]);
        }
        bfd
    };
    run(ld.args(["--build-id=none", "-pie", "-e", "_start", "-o", "out", "input.o"]));
    (fs::read(dir.path().join("input.o")).unwrap(), fs::read(dir.path().join("out")).unwrap())
}

fn section<'a>(image: &Elf<'a>, name: &[u8]) -> Section<'a> {
    *image.sections.iter().find(|s| s.name == name).unwrap()
}

// This fixture has one input file with no discarded, merged or undefined
// symbols. Each section starts at its namesake output section's base.
fn validate(input: &[u8], output: &[u8], mode: Mode) -> Result<usize, ReadError> {
    let object = parse(input)?;
    let image = parse_pie(output)?;
    mapping::check_pie(&image)?;
    let address = |_: usize, i: usize| Some(section(&image, object.sections[i].name).addr);
    let target = |_: usize, r: &Rela| {
        let s = object.symbols[r.symbol];
        address(0, s.section)?.checked_add(s.value)
    };
    check(std::slice::from_ref(&object), &image, address, target, mode)
}

fn u64_at(bytes: &[u8], start: usize) -> u64 {
    u64::from_le_bytes(bytes[start..start + 8].try_into().unwrap())
}

fn overwrite(bytes: &mut [u8], start: usize, value: u64) {
    bytes[start..start + 8].copy_from_slice(&value.to_le_bytes());
}

#[test]
fn mixed_tables_no_pointers_and_multiple_bitmap_windows() {
    for mode in [Mode::Rela, Mode::Relr] {
        let (input, output) = link(mode, ".quad 42");
        assert_eq!(validate(&input, &output, mode).unwrap(), 0);
        let (input, output) = link(mode, ".quad _start\n.byte 1\n.quad _start+1");
        assert_eq!(validate(&input, &output, mode).unwrap(), 2);
        let image = parse_pie(&output).unwrap();
        if mode == Mode::Relr {
            assert_eq!(section(&image, b".relr.dyn").size, 8);
            assert_eq!(section(&image, b".rela.dyn").size, 24);
        }
    }
    let (input, output) = link(Mode::Relr, ".rept 130\n.quad _start\n.endr");
    assert_eq!(validate(&input, &output, Mode::Relr).unwrap(), 130);
}

#[test]
fn exact_rela_sites_symbols_and_addends() {
    let (input, output) = link(Mode::Rela, ".quad _start,_start");
    let image = parse_pie(&output).unwrap();
    let rela = section(&image, b".rela.dyn").offset as usize;
    let data = section(&image, b".data");
    let site = u64_at(&output, rela);
    let value = u64_at(&output, rela + 16);
    for (pos, changed) in [
        (rela, site + 1),
        (rela + 24, site),
        (rela + 8, 8 | (1 << 32)),
        (rela + 8, 1),
        (rela + 16, value + 1),
        (data.offset as usize, value + 1),
    ] {
        let mut bad = output.clone();
        overwrite(&mut bad, pos, changed);
        assert!(matches!(validate(&input, &bad, Mode::Rela), Err(ReadError::Malformed(_))));
    }
    // A plausible but different symbol address in *both* places must fail.
    let mut bad = output.clone();
    overwrite(&mut bad, rela + 16, value + 1);
    overwrite(&mut bad, data.offset as usize, value + 1);
    assert!(matches!(validate(&input, &bad, Mode::Rela), Err(ReadError::Malformed(_))));
    assert!(validate(&input, &output, Mode::Relr).is_err());
}

#[test]
fn relr_checks_semantics_and_accepts_alternative_encodings() {
    let (input, output) = link(Mode::Relr, ".quad _start,_start");
    let image = parse_pie(&output).unwrap();
    let table = section(&image, b".relr.dyn");
    let data = section(&image, b".data");
    assert_eq!(table.size, 16);
    let offset = table.offset as usize;
    for (base, second, accepted) in [
        (data.addr, 3, true),             // bitmap
        (data.addr, data.addr + 8, true), // explicit
        (data.addr, 1, false),            // missing
        (data.addr, data.addr, false),    // duplicate
        (data.addr, 5, false),            // unexpected
        (3, 3, false),                    // bitmap without base
        (u64::MAX - 1, 1, false),         // address overflow
    ] {
        let mut candidate = output.clone();
        overwrite(&mut candidate, offset, base);
        overwrite(&mut candidate, offset + 8, second);
        assert_eq!(validate(&input, &candidate, Mode::Relr).is_ok(), accepted, "{base:#x} {second:#x}");
    }
    let mut bad = output.clone();
    bad[data.offset as usize] ^= 1;
    assert!(validate(&input, &bad, Mode::Relr).is_err());
    assert!(validate(&input, &output, Mode::Rela).is_err());
}

#[test]
fn loader_view_must_agree_with_every_generated_section() {
    for mode in [Mode::Rela, Mode::Relr] {
        let (input, output) = link(mode, ".quad _start");
        let image = parse_pie(&output).unwrap();
        assert_eq!(validate(&input, &output, mode).unwrap(), 1);
        let dynamic = section(&image, b".dynamic");
        // Mutate every tag value, including any padding after DT_NULL.
        for at in (0..dynamic.size).step_by(16) {
            let mut bad = output.clone();
            bad[(dynamic.offset + at + 8) as usize] ^= 1;
            assert!(validate(&input, &bad, mode).is_err(), "accepted dynamic value at {at:#x}");
        }
        let mut repeated = output.clone();
        let start = dynamic.offset as usize;
        repeated.copy_within(start..start + 16, start + 16);
        assert!(validate(&input, &repeated, mode).is_err());

        let ph = image.segments.iter().position(|p| p.kind == 2).unwrap();
        let at = image.phoff as usize + 56 * ph;
        for offset in [0, 4, 8, 16, 32, 40, 48] {
            let mut bad = output.clone();
            bad[at + offset] ^= 1;
            assert!(validate(&input, &bad, mode).is_err(), "accepted PT_DYNAMIC change at {offset}");
        }
        for section in image.sections.iter().filter(|s| bald_validate_pie::generated(s.name)) {
            if matches!(section.name, b".dynstr" | b".dynsym" | b".hash" | b".gnu.hash") {
                let mut bad = output.clone();
                bad[section.offset as usize] ^= 1;
                assert!(validate(&input, &bad, mode).is_err(), "accepted {:?}", section.name);
            }
        }
        // A non-allocated RELA table does not evade the PIE record checker.
        let mut hidden = parse_pie(&output).unwrap();
        let mut extra = section(&image, if mode == Mode::Rela { b".rela.dyn" } else { b".relr.dyn" });
        extra.name = b".other";
        extra.flags = 0;
        hidden.sections.push(extra);
        assert!(matches!(check(&[], &hidden, |_, _| None, |_, _| None, mode),
            Err(ReadError::Malformed(s)) if s.contains("unexpected dynamic table")));
    }
}

#[test]
fn targets_must_share_the_load_bias() {
    let (input, output) = link(Mode::Rela, ".quad 42");
    let object = parse(&input).unwrap();
    let image = parse_pie(&output).unwrap();
    let address = |_: usize, i: usize| Some(section(&image, object.sections[i].name).addr);
    let result = check(std::slice::from_ref(&object), &image, address, |_, _| None, Mode::Rela);
    assert!(matches!(result, Err(ReadError::Unsupported(s)) if s.contains("target outside load image")));
}
