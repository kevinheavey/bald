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
