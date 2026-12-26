//! A compiler's `-print-file-name` answer, remembered across links.
//!
//! An ld.lld-mode LLVM LTO link has no `-plugin` from its driver, so it asks
//! `clang -print-file-name=LLVMgold.so`: a process that maps libclang-cpp and
//! libLLVM and takes 11-13 ms, a third of a small LTO link. Links whose
//! relink cache is on keep a found answer in the user's cache directory,
//! keyed by the compiler the name resolves to on `PATH` (its path, its
//! canonical path and that file's identity) and `COMPILER_PATH`, which
//! clang also searches. A remembered plugin that is no longer a file is
//! asked for again; an answer naming no file is never kept. A plugin newly
//! placed earlier in the compiler's own search, with the compiler unchanged,
//! is not seen, as for the relink cache (`bald_elf_lto_relink`).
use std::path::{Path, PathBuf};

const FORMAT: &str = "bald print-file-name 1";

/// `driver -print-file-name=file` when it names a file.
pub(crate) fn print_file_name(driver: &str, file: &str, remember: bool) -> Option<String> {
    let slot = remember.then(|| slot(driver, file)).flatten();
    if let Some((path, key)) = &slot
        && let Some(found) = recall(path, key)
    {
        return Some(found);
    }
    let mut command = std::process::Command::new(driver);
    let output = bald_process_lifetime::child::output(command.arg(format!("-print-file-name={file}"))).ok()?;
    let reported = std::str::from_utf8(&output.stdout).ok()?.trim().to_owned();
    if !Path::new(&reported).is_file() {
        return None;
    }
    if let Some((path, key)) = &slot {
        store(path, key, &reported);
    }
    Some(reported)
}

/// Where the answer for `driver` is kept, and the key it must match.
fn slot(driver: &str, file: &str) -> Option<(PathBuf, String)> {
    let resolved = on_path(driver)?;
    let canonical = resolved.canonicalize().ok()?;
    let identity = identity(&canonical)?;
    let compiler_path = bald_env::get(bald_env::Var::CompilerPath).unwrap_or_default();
    let key = format!(
        "{FORMAT}\n{file}\n{}\n{}\n{identity}\n{}\n",
        resolved.display(),
        canonical.display(),
        compiler_path.to_string_lossy()
    );
    let hash = key
        .bytes()
        .fold(0xcbf2_9ce4_8422_2325_u64, |hash, byte| (hash ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3));
    let root = bald_default_cache::user_cache_root()?;
    Some((root.join("bald").join("discovery").join(format!("{driver}-{hash:016x}")), key))
}

/// The executable `name` names on `PATH`, as the spawn finds it.
fn on_path(name: &str) -> Option<PathBuf> {
    let path = bald_env::get(bald_env::Var::Path)?;
    std::env::split_paths(&path).map(|directory| directory.join(name)).find(|candidate| executable(candidate))
}

fn executable(path: &Path) -> bool {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        std::fs::metadata(path).is_ok_and(|metadata| metadata.is_file() && metadata.permissions().mode() & 0o111 != 0)
    }
    #[cfg(not(unix))]
    {
        path.is_file()
    }
}

/// The compiler file's identity: a reinstalled or upgraded compiler differs.
fn identity(path: &Path) -> Option<String> {
    let metadata = std::fs::metadata(path).ok()?;
    let modified = metadata.modified().ok()?.duration_since(std::time::UNIX_EPOCH).ok()?.as_nanos();
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt as _;
        Some(format!("{} {} {} {modified}", metadata.dev(), metadata.ino(), metadata.len()))
    }
    #[cfg(not(unix))]
    {
        Some(format!("{} {modified}", metadata.len()))
    }
}

fn recall(path: &Path, key: &str) -> Option<String> {
    let text = std::fs::read_to_string(path).ok()?;
    let answer = text.strip_prefix(key)?.strip_suffix('\n')?;
    (!answer.contains('\n') && Path::new(answer).is_file()).then(|| answer.to_owned())
}

/// Keep the answer; a failure only means asking again next time.
fn store(path: &Path, key: &str, answer: &str) {
    let Some(directory) = path.parent() else { return };
    if std::fs::create_dir_all(directory).is_err() {
        return;
    }
    let mut temporary = path.as_os_str().to_owned();
    temporary.push(format!(".{}.tmp", std::process::id()));
    let temporary = PathBuf::from(temporary);
    let write = |file: &mut std::fs::File| std::io::Write::write_all(file, format!("{key}{answer}\n").as_bytes());
    let _ = bald_atomic_write::replace_named(path, &temporary, |name| std::fs::File::create(name), write);
}

#[cfg(test)]
mod tests {
    use super::{recall, store};

    #[test]
    fn a_kept_answer_must_match_its_key_and_still_name_a_file() {
        let directory = tempfile::tempdir().unwrap();
        let plugin = directory.path().join("LLVMgold.so");
        std::fs::write(&plugin, b"").unwrap();
        let slot = directory.path().join("discovery").join("clang-0");
        let answer = plugin.to_str().unwrap();
        store(&slot, "key\n", answer);
        assert_eq!(recall(&slot, "key\n").as_deref(), Some(answer));
        assert_eq!(recall(&slot, "other\n"), None);
        std::fs::remove_file(&plugin).unwrap();
        assert_eq!(recall(&slot, "key\n"), None);
    }
}
