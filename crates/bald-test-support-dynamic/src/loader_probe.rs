use std::path::Path;
use std::process::Command;

use crate::elf_core::{TestDir, output_ok};

pub enum Lookup {
    Absolute(usize),
    IntFunction(i32),
}

/// Check a loader lookup in its own process so a bad image can crash in isolation.
pub fn check(t: &TestDir, library: &Path, symbol: &str, lookup: Lookup) {
    let source = t.path("loader-probe.rs");
    let probe = t.path("loader-probe");
    std::fs::write(&source, include_str!("fixtures/loader_probe.rs")).unwrap();
    let rustc = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    output_ok(
        Command::new(rustc).args(["--edition=2024", "--crate-name=loader_probe"]).arg(source).arg("-o").arg(&probe),
        "compile Rust loader probe",
    );
    let (kind, expected) = match lookup {
        Lookup::Absolute(address) => ("absolute", address.to_string()),
        Lookup::IntFunction(value) => ("int-function", value.to_string()),
    };
    output_ok(Command::new(probe).arg(library).args([symbol, kind, &expected]), "check runtime loader lookup");
}

/// Whether the host's glibc is at least `major.minor` (`getconf
/// GNU_LIBC_VERSION`). Cases ported from glibc's own testsuite check the
/// loader they were written against; on an older one a GNU ld link fails
/// them alike, so they say why and skip.
pub fn glibc_at_least(major: u32, minor: u32) -> bool {
    let version = Command::new("getconf").arg("GNU_LIBC_VERSION").output().ok().and_then(|output| {
        let text = String::from_utf8(output.stdout).ok()?;
        let (found_major, found_minor) = text.trim().strip_prefix("glibc ")?.split_once('.')?;
        let found_minor = found_minor.split(|c: char| !c.is_ascii_digit()).next()?;
        Some((found_major.parse::<u32>().ok()?, found_minor.parse::<u32>().ok()?))
    });
    let ok = version.is_some_and(|found| found >= (major, minor));
    if !ok {
        eprintln!("skipping: needs glibc {major}.{minor}'s loader behaviour (host: {version:?})");
    }
    ok
}
