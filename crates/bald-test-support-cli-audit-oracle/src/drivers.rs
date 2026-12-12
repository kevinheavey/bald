//! The audited drivers.

use std::path::{Path, PathBuf};

use bald_test_support_lld::{Flavor, reference_lld_path};

/// The provisioned GNU MinGW cross-linker.
pub const MINGW_LD: &str = "/opt/bald-test/binutils-2.44-x86_64-w64-mingw32/bin/x86_64-w64-mingw32-ld";

/// One driver: how Bald is asked for it, and the reference it is held to.
#[derive(Clone, Debug)]
pub struct Driver {
    pub name: &'static str,
    /// The standalone binary.
    pub package: &'static str,
    pub flavor: &'static str,
    /// Clang's target for the fixture object.
    pub target: &'static str,
    /// Flags every link of the fixture needs.
    pub flags: Vec<&'static str>,
    /// The pinned option table under `crates/bald-driver-options/src`.
    pub schema: &'static str,
    pub reference: PathBuf,
    /// A flag that makes the reference warn, and the warning policy flags.
    pub warning: Vec<&'static str>,
    pub fatal: Vec<&'static str>,
    pub nonfatal: Vec<&'static str>,
    pub quiet: Vec<&'static str>,
}

/// The GNU-syntax drivers, which Bald reaches through argv[0] rather than
/// `-flavor`.
pub fn is_gnu(name: &str) -> bool {
    matches!(name, "elf-gnu" | "native-elf" | "mingw-gnu")
}

/// `directory`'s binary of `package`.
pub fn binary(directory: &Path, package: &str) -> PathBuf {
    directory.join(format!("{package}{}", std::env::consts::EXE_SUFFIX))
}

/// Every audited driver, in report order.
pub fn drivers(gnu_ld: &Path, mingw_ld: &Path) -> Vec<Driver> {
    let elf = ("x86_64-unknown-linux-gnu", vec!["-e", "entry"]);
    let unknown_z = vec!["-z", "cli-audit-unknown"];
    let gnu_policy = || (vec!["--fatal-warnings"], vec!["--no-fatal-warnings"], vec!["--no-warnings"]);
    let lld = |flavor| reference_lld_path(flavor);
    let (fatal, nonfatal, quiet) = gnu_policy();
    let gnu = Driver {
        name: "elf-gnu",
        package: "bald-elf",
        flavor: "ld.bfd",
        target: elf.0,
        flags: elf.1.clone(),
        schema: "elf",
        reference: gnu_ld.to_path_buf(),
        warning: unknown_z.clone(),
        fatal,
        nonfatal,
        quiet,
    };
    let (fatal, nonfatal, quiet) = gnu_policy();
    let elf_lld = Driver {
        name: "elf-lld",
        flavor: "ld.lld",
        reference: lld(Flavor::LdLld),
        fatal,
        nonfatal,
        quiet,
        ..gnu.clone()
    };
    let macho = Driver {
        name: "macho",
        package: "bald-macho",
        flavor: "ld64.lld",
        target: "x86_64-apple-macos11.0",
        flags: vec!["-arch", "x86_64", "-platform_version", "macos", "11.0", "11.0", "-dylib"],
        schema: "macho",
        reference: lld(Flavor::Ld64Lld),
        warning: vec!["-s"],
        fatal: vec!["-fatal_warnings"],
        nonfatal: vec![],
        quiet: vec!["-w"],
    };
    let coff = Driver {
        name: "coff",
        package: "bald-pe",
        flavor: "lld-link",
        target: "x86_64-pc-windows-msvc",
        flags: vec!["/entry:entry", "/subsystem:console"],
        schema: "coff",
        reference: lld(Flavor::LldLink),
        warning: vec!["/align:4096"],
        fatal: vec!["/WX"],
        nonfatal: vec!["/WX:NO"],
        quiet: vec![],
    };
    let (fatal, nonfatal, quiet) = gnu_policy();
    let mingw = Driver {
        name: "mingw",
        package: "bald-pe",
        flavor: "ld.lld",
        target: "x86_64-pc-windows-msvc",
        flags: vec!["-m", "i386pep", "-e", "entry", "--subsystem", "console"],
        schema: "mingw",
        reference: lld(Flavor::LdLld),
        warning: vec![],
        fatal,
        nonfatal,
        quiet,
    };
    let mingw_gnu = Driver {
        name: "mingw-gnu",
        flavor: "ld.bfd",
        flags: vec!["-e", "entry", "--subsystem", "console"],
        reference: mingw_ld.to_path_buf(),
        ..mingw.clone()
    };
    let (fatal, nonfatal, quiet) = gnu_policy();
    let wasm = Driver {
        name: "wasm",
        package: "bald-wasm",
        flavor: "wasm-ld",
        target: "wasm32-unknown-unknown",
        flags: vec!["--no-entry", "--export=entry"],
        schema: "",
        reference: lld(Flavor::WasmLd),
        warning: unknown_z,
        fatal,
        nonfatal,
        quiet,
    };
    let native = Driver { name: "native-elf", ..gnu.clone() };
    vec![gnu, native, elf_lld, macho, coff, mingw, mingw_gnu, wasm]
}
