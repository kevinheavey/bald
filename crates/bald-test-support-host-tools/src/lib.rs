pub mod asm_links;
pub mod elf_image;
pub mod elf_symbols;
pub mod gcc_links;
pub mod pe_fixtures;

use std::path::PathBuf;
use std::process::{Command, Output};

/// For [`skip_unless`], whose callers need not depend on the base crate.
pub fn print_skip(message: &str) {
    bald_test_support_base::print_skip(message);
}

/// Skip this test when a prerequisite is missing, with the caller's reason
/// ("skipping: ...") or else the prerequisite's own text.
#[macro_export]
macro_rules! skip_unless {
    ($ready:expr) => ($crate::skip_unless!($ready, "skipping: needs {}", stringify!($ready)));
    ($ready:expr, $($reason:tt)+) => {
        if !$ready {
            $crate::print_skip(&format!($($reason)+));
            return;
        }
    };
}

/// Can `clang` assemble for every one of `triples`? Distributions build
/// different backends (LLVM's Windows installer has no PowerPC, SPARC,
/// s390x or LoongArch), so names the first missing one, so the caller skips
/// visibly ("skipping:").
pub fn clang_targets(triples: &[&str]) -> bool {
    static SEEN: bald_par::Mutex<Vec<(String, bool)>> = bald_par::Mutex::new(Vec::new());
    let supports = |triple: &str| {
        if let Some(ok) = SEEN.with(|seen| seen.iter().find(|(seen, _)| seen == triple).map(|&(_, ok)| ok)) {
            return ok;
        }
        let ok = tempfile::tempdir().is_ok_and(|dir| {
            let src = dir.path().join("probe.s");
            std::fs::write(&src, "").is_ok()
                && Command::new("clang")
                    .arg(format!("--target={triple}"))
                    .arg("-c")
                    .arg(&src)
                    .arg("-o")
                    .arg(dir.path().join("probe.o"))
                    .output()
                    .is_ok_and(|output| output.status.success())
        });
        SEEN.with(|seen| seen.push((triple.to_owned(), ok)));
        ok
    };
    match triples.iter().find(|triple| !supports(triple)) {
        Some(triple) => {
            eprintln!("skipping: clang cannot target {triple}");
            false
        }
        None => true,
    }
}

pub fn gnu_ld() -> PathBuf {
    std::env::var_os("BALD_REFERENCE_GNU_LD")
        .map_or_else(|| PathBuf::from("/opt/bald-test/binutils-2.44/bin/ld"), PathBuf::from)
}

/// The GNU ld for PPC64 that `BALD_REFERENCE_PPC64_LD` names, if any.
pub fn reference_ppc64_ld() -> Option<PathBuf> {
    std::env::var_os("BALD_REFERENCE_PPC64_LD").filter(|path| !path.is_empty()).map(PathBuf::from)
}

/// The relocation grid's GNU binutils 2.44 (scripts/reloc-grid/fetch-binutils.sh):
/// `RELOC_GRID_BINUTILS`, else `binutils-2.44` under `RELOC_GRID_WORK` or the
/// temporary directory's `reloc-grid`.
pub fn reloc_grid_binutils() -> PathBuf {
    std::env::var_os("RELOC_GRID_BINUTILS").map_or_else(
        || {
            std::env::var_os("RELOC_GRID_WORK")
                .map_or_else(|| std::env::temp_dir().join("reloc-grid"), PathBuf::from)
                .join("binutils-2.44")
        },
        PathBuf::from,
    )
}

pub fn have(tools: &[&str]) -> bool {
    for tool in tools {
        if !bald_test_support_base::tool_runs(tool) {
            eprintln!("skipping: {tool} missing");
            return false;
        }
    }
    true
}

pub fn ok(command: &mut Command, what: &str) -> Output {
    let out = command.output().unwrap_or_else(|error| panic!("{what}: {error}"));
    assert!(out.status.success(), "{what} failed:\n{}", String::from_utf8_lossy(&out.stderr));
    out
}

pub fn works(program: &str, args: &[&str]) -> bool {
    Command::new(program).args(args).output().is_ok_and(|out| out.status.success())
}
