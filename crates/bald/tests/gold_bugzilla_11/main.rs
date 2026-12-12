//! Reproducers from GNU gold's bug tracker (sourceware.org/bugzilla,
//! product binutils, component gold), PRs 20324-21215, run against Bald to
//! check whether it shares each bug. Each test names its PR
//! (`pr_NNNNN_...`) and asserts the correct behaviour (what gold's fix or
//! GNU ld does); a test Bald fails is ignored with the reason.

#![cfg(not(windows))]

use bald_test_support_gold::{Fixture, no_crash, rejected, stderr, stdout};

mod cross;
mod inputs;
mod x86;

/// The 32-bit little-endian word at `offset` in `bytes`.
fn le32(bytes: &[u8], offset: usize) -> u32 {
    u32::from_le_bytes(bytes[offset..offset + 4].try_into().unwrap())
}

/// The 32-bit big-endian word at `offset` in `bytes`.
fn be32(bytes: &[u8], offset: usize) -> u32 {
    u32::from_be_bytes(bytes[offset..offset + 4].try_into().unwrap())
}

/// Sign-extend the low `bits` bits of `value`.
fn sext(value: u64, bits: u32) -> i64 {
    let shift = 64 - bits;
    ((value << shift) as i64) >> shift
}

/// `(name, value, section index)` of every `.dynsym` entry of `file`.
fn dynsyms(f: &Fixture, file: &str) -> Vec<(String, u64, String)> {
    f.readelf(&["--dyn-syms"], file)
        .lines()
        .filter_map(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            if fields.len() < 8 || !fields[0].ends_with(':') {
                return None;
            }
            let value = u64::from_str_radix(fields[1], 16).ok()?;
            Some((fields[7].to_string(), value, fields[6].to_string()))
        })
        .collect()
}
