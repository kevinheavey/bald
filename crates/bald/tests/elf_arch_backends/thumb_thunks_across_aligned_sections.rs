#![cfg(target_os = "linux")]
//! Thumb range-extension thunks between sections aligned so far apart that
//! each thunk island, padded to the output's alignment, moves the code after
//! it by a large part of a branch's reach. These are lld's
//! `arm-thumb-condbranch-thunk.s` and `arm-thumb-range-thunk-os.s`, which lld
//! links; bald stopped with "branch ... became out of range after its batch
//! was finalized". A conditional `b<c>.w` (±1 MiB) planned as near was
//! pushed out of range by an island, and a backward `bl` after an island
//! was taken as direct without the island's own bytes.

use bald_test_support_base::bald_as;
use bald_test_support_base::elf_tools::{available, read_at_va, readelf};
use bald_test_support_drivers::{CheckedCommand, llvm_mc_file};
use bald_test_support_host_tools::skip_unless;
use std::path::Path;
use std::process::Command;

/// `FUNCTION nn` opens `tfuncnn`, a Thumb function in its own section
/// aligned to `align`.
fn source(align: u32, body: &str) -> String {
    format!(
        " .syntax unified\n .macro FUNCTION suff\n .section .text.\\suff\\(), \"ax\", %progbits\n .thumb\n \
         .balign {align:#x}\n .globl tfunc\\suff\\()\n .type tfunc\\suff\\(), %function\n\
         tfunc\\suff\\():\n bx lr\n .endm\n{body}"
    )
}

/// Each symbol of `file` but mapping symbols, by its address (Thumb bit clear).
fn symbols(file: &Path) -> Vec<(u64, String)> {
    let out = Command::new(readelf()).arg("-sW").arg(file).checked_output();
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    (text.lines())
        .filter_map(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            let value = u64::from_str_radix(fields.get(1)?, 16).ok()?;
            let named = fields.len() >= 8 && fields[0].ends_with(':') && !fields[7].starts_with('$');
            named.then(|| (value & !1, fields[7].to_owned()))
        })
        .collect()
}

/// The mnemonic and destination of the Thumb-2 `bl`, `b.w` or `b<c>.w` at
/// `va` (objdump is too slow over these images' padding).
fn decode(image: &Path, va: u64) -> (&'static str, u64) {
    let bytes = read_at_va(image, va, 4);
    let (hw1, hw2) =
        (u32::from(u16::from_le_bytes([bytes[0], bytes[1]])), u32::from(u16::from_le_bytes([bytes[2], bytes[3]])));
    assert_eq!(hw1 >> 11, 0b11110, "no 32-bit branch at {va:#x}");
    let (s, j1, j2, imm11) = (hw1 >> 10 & 1, hw2 >> 13 & 1, hw2 >> 11 & 1, hw2 & 0x7ff);
    let (mnemonic, offset) = match (hw2 >> 12 & 1, hw2 >> 14 & 1) {
        (0, _) => {
            let mnemonic = match hw1 >> 6 & 0xf {
                0 => "beq.w",
                1 => "bne.w",
                cond => panic!("condition {cond} at {va:#x}"),
            };
            let imm = s << 20 | j2 << 19 | j1 << 18 | (hw1 & 0x3f) << 12 | imm11 << 1;
            (mnemonic, i64::from((imm << 11) as i32 >> 11))
        }
        (_, link) => {
            let (i1, i2) = (!(j1 ^ s) & 1, !(j2 ^ s) & 1);
            let imm = s << 24 | i1 << 23 | i2 << 22 | (hw1 & 0x3ff) << 12 | imm11 << 1;
            (if link == 1 { "bl" } else { "b.w" }, i64::from((imm << 7) as i32 >> 7))
        }
    };
    (mnemonic, va.wrapping_add_signed(4 + offset))
}

/// Link `body` with bald as `ld.lld` and check that each branch, in order,
/// reaches `expected`'s target directly or through a thunk named for it.
fn check(name: &str, align: u32, body: &str, expected: &[(&str, &str, &str)]) {
    let dir = tempfile::tempdir().unwrap();
    let flags = ["-arm-add-build-attributes"];
    let obj = llvm_mc_file(dir.path(), "thumbv7a-none-linux-gnueabi", &flags, name, source(align, body));
    let image = dir.path().join(name);
    let mut command = Command::new(bald_as(dir.path(), "ld.lld"));
    command.env("BALD_CACHE", "0").arg(&obj).arg("-o").arg(&image).checked_as("bald");
    let symbols = symbols(&image);
    let address = |name: &str| symbols.iter().find(|(_, symbol)| *symbol == name).map(|&(address, _)| address).unwrap();
    let mut previous = ("", 0);
    for &(function, want, target) in expected {
        // `_start` is all branches; a `tfunc` opens with a `bx lr`.
        let index = if previous.0 == function { previous.1 + 1 } else { 0 };
        previous = (function, index);
        let site = address(function) + u64::from(function != "_start") * 2 + index * 4;
        let (mnemonic, destination) = decode(&image, site);
        assert_eq!(mnemonic, want, "{name}: {function} at {site:#x}");
        let labels: Vec<&str> =
            symbols.iter().filter(|(at, _)| *at == destination).map(|(_, label)| label.as_str()).collect();
        let reaches =
            |label: &&str| *label == target || label.contains("Thunk") && label.ends_with(&format!("_{target}"));
        assert!(labels.iter().any(reaches), "{name}: {function} {mnemonic} reaches {labels:?}, not {target}");
    }
}

#[test]
fn thumb_conditional_branches_take_thunks_between_widely_aligned_sections() {
    skip_unless!(available("llvm-mc"), "skipping: llvm-mc is not available");
    let mut body = String::from(
        " .globl _start\n_start:\n FUNCTION 00\n bl tfunc33\n FUNCTION 01\n beq.w tfunc02\n bne.w tfunc05\n \
         FUNCTION 02\n bne.w tfunc05\n beq.w tfunc00\n",
    );
    for n in 3..=33 {
        body += &format!(" FUNCTION {n:02}\n");
        match n {
            10 => body += " beq.w tfunc03\n",
            33 => body += " b.w tfunc00\n",
            _ => {}
        }
    }
    let expected = [
        ("tfunc00", "bl", "tfunc33"),
        ("tfunc01", "beq.w", "tfunc02"),
        ("tfunc01", "bne.w", "tfunc05"),
        ("tfunc02", "bne.w", "tfunc05"),
        ("tfunc02", "beq.w", "tfunc00"),
        ("tfunc10", "beq.w", "tfunc03"),
        ("tfunc33", "b.w", "tfunc00"),
    ];
    check("condbranch", 0x8_0000, &body, &expected);
}

#[test]
fn thumb_backward_calls_after_a_widely_aligned_thunk_island_take_thunks() {
    skip_unless!(available("llvm-mc"), "skipping: llvm-mc is not available");
    let mut body = String::from(
        " .section .text, \"ax\", %progbits\n .thumb\n .globl _start\n_start:\n bl tfunc00\n bl tfunc15\n bl tfunc16\n",
    );
    for n in 0..=33 {
        body += &format!(" FUNCTION {n:02}\n");
        match n {
            2 => body += " b.w tfunc28\n",
            15 => body += " bl tfunc00\n bl tfunc01\n bl tfunc32\n bl tfunc33\n",
            28 => body += " b.w tfunc02\n",
            32 | 33 => body += " bl tfunc15\n bl tfunc16\n",
            _ => {}
        }
    }
    let expected = [
        ("_start", "bl", "tfunc00"),
        ("_start", "bl", "tfunc15"),
        ("_start", "bl", "tfunc16"),
        ("tfunc02", "b.w", "tfunc28"),
        ("tfunc15", "bl", "tfunc00"),
        ("tfunc15", "bl", "tfunc01"),
        ("tfunc15", "bl", "tfunc32"),
        ("tfunc15", "bl", "tfunc33"),
        ("tfunc28", "b.w", "tfunc02"),
        ("tfunc32", "bl", "tfunc15"),
        ("tfunc32", "bl", "tfunc16"),
        ("tfunc33", "bl", "tfunc15"),
        ("tfunc33", "bl", "tfunc16"),
    ];
    check("range_thunk_os", 0x10_0000, &body, &expected);
}
