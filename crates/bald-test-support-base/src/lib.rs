use std::path::{Path, PathBuf};

pub mod cross;
pub mod elf_core;
pub mod elf_libc;
pub mod elf_tools;
pub mod fs;
#[cfg(target_os = "linux")]
pub mod guard_pages;

pub fn tool_runs(program: &str) -> bool {
    bald_test_support_lld::tool_version_status(program).is_some()
}

pub fn skip<T>(reason: &str) -> Option<T> {
    eprintln!("skipping: {reason}");
    None
}

/// Print a whole skip message. The skip census finds them by their first word.
pub fn print_skip(message: &str) {
    assert!(message.starts_with("skipping: "), "the skip census would miss {message:?}");
    eprintln!("{message}");
}

/// The links a test runs inherit `.cargo/config.toml`'s `[env]`; a test binary
/// started by hand has none, and its links would take production defaults.
fn require_test_environment() {
    static CHECKED: bald_par::Once<()> = bald_par::Once::new();
    CHECKED.get_or_init(|| {
        let names = ["BALD_INTERNAL_REPLACE_SPACING", "BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL"];
        let missing: Vec<&str> = names.into_iter().filter(|name| std::env::var_os(name).is_none()).collect();
        let advice = "run tests through cargo, or set them as .cargo/config.toml does";
        assert!(missing.is_empty(), "{} unset: {advice}", missing.join(" and "));
    });
}

/// Locate the `bald` binary Cargo builds alongside its integration tests.
pub fn bald_executable() -> PathBuf {
    require_test_environment();
    if let Some(path) = std::env::var_os("CARGO_BIN_EXE_bald") {
        return path.into();
    }

    // Run directly, a test has no CARGO_BIN_EXE_bald. Its binary sits in
    // target/<profile>/deps, or target/<profile>/build/bald/<hash>/out with
    // Cargo's build directory: take the nearest enclosing `bald`.
    let test_executable = std::env::current_exe().expect("locate integration-test executable");
    let name = format!("bald{}", std::env::consts::EXE_SUFFIX);
    test_executable
        .ancestors()
        .skip(1)
        .map(|directory| directory.join(&name))
        .find(|candidate| candidate.is_file())
        .expect("bald is built next to its integration tests")
}
/// Run GNU ELF fixtures through Bald's named BFD driver.
pub fn bald_bfd_executable() -> PathBuf {
    static BIN: bald_par::Once<PathBuf> = bald_par::Once::new();
    BIN.get_or_init(|| {
        // A static is never dropped, so a temporary directory leaked per test
        // process. Keep one per build of Bald (a Windows link may be a copy)
        // beside it; racing processes stage a link and move it into place.
        let binary = bald_executable();
        let meta = std::fs::metadata(&binary).expect("stat bald");
        let time = meta.modified().unwrap().duration_since(std::time::UNIX_EPOCH).unwrap();
        let dir = binary.with_file_name(format!("bald-bfd-driver/{:x}-{:x}", meta.len(), time.as_nanos()));
        let link = dir.join(format!("ld.bfd{}", std::env::consts::EXE_SUFFIX));
        if !link.exists() {
            std::fs::create_dir_all(&dir).expect("BFD driver directory");
            let staging = tempfile::tempdir_in(&dir).expect("BFD driver staging");
            let _ = std::fs::rename(bald_as(staging.path(), "ld.bfd"), &link);
            assert!(link.exists(), "place {}", link.display());
        }
        link
    })
    .clone()
}

pub fn stage_bfd_linker(binary: impl AsRef<Path>, linker: impl AsRef<Path>) -> std::io::Result<()> {
    bald_test_support_lld::stage_gcc_linker(binary.as_ref(), linker.as_ref())
}
pub mod bytes;

/// `dir/name`, a link to bald, so Bald runs as the named driver.
pub fn bald_as(dir: &Path, name: &str) -> PathBuf {
    // Named as the system runs it: `ld.lld` becomes `ld.lld.exe` on Windows,
    // and a name already carrying the suffix keeps it once.
    let suffix = std::env::consts::EXE_SUFFIX;
    let link = dir.join(if name.ends_with(suffix) { name.to_owned() } else { format!("{name}{suffix}") });
    if !link.exists() {
        let binary = bald_executable();
        if name == "ld" && cfg!(unix) {
            stage_bfd_linker(binary, &link).unwrap();
        } else {
            fs::make_file_link(binary, &link).unwrap();
        }
    }
    link
}
