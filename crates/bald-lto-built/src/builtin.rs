use anyhow::{Context, Result, ensure};
use std::{
    io::Write,
    path::{Path, PathBuf},
};

include!(concat!(env!("OUT_DIR"), "/built.rs"));

/// The build SDK is a default; explicit runtime selections remain authoritative.
pub fn library_path() -> PathBuf {
    PathBuf::from(LIBRARY)
}

/// The LLVM major of the build SDK's libLTO; `None` when LTO is disabled.
pub fn library_major() -> Option<u32> {
    VERSION.split('.').next()?.parse().ok()
}

/// Whether Cargo built and embedded a helper (it needs a shared LLVM SDK).
pub fn embedded() -> bool {
    !HELPER.is_empty()
}

pub fn library() -> Option<PathBuf> {
    if LIBRARY.is_empty() {
        return None;
    }
    let path = library_path();
    path.is_file().then_some(path)
}

/// Materialize the helper only for a compatible runtime. LLVM's caller also
/// verifies that both libraries share the exact same loaded LLVM instance.
pub fn helper(version: &str) -> Result<Option<PathBuf>> {
    if HELPER.is_empty() || version != format!("LLVM version {VERSION}") {
        return Ok(None);
    }
    let hash: String = bald_sha256::sha256(HELPER).iter().map(|b| format!("{b:02x}")).collect();
    let directory = private_directory()?.join(hash);
    create_private(&directory)?;
    materialize(&directory).map(Some)
}

fn materialize(directory: &Path) -> Result<PathBuf> {
    let path = directory.join(NAME);
    if std::fs::read(&path).is_ok_and(|bytes| bytes == HELPER) {
        return Ok(path);
    }
    let mut temporary = tempfile::NamedTempFile::new_in(directory)?;
    temporary.write_all(HELPER)?;
    if let Err(error) = temporary.persist_noclobber(&path) {
        // Another process may already have published and loaded this DLL.
        // Accept identical bytes without replacing a file that could be live.
        if !std::fs::read(&path).is_ok_and(|bytes| bytes == HELPER) {
            return Err(error).with_context(|| {
                format!("installing embedded LTO helper {}; remove a corrupt cached helper and retry", path.display())
            });
        }
    }
    Ok(path)
}

/// `$XDG_CACHE_HOME/bald/lto` (or its platform equivalent), private to
/// this user.
pub fn private_directory() -> Result<PathBuf> {
    #[cfg(unix)]
    let root = bald_env::get(bald_env::Var::XdgCacheHome)
        .map(PathBuf::from)
        .or_else(|| {
            bald_env::get(bald_env::Var::Home).and_then(|home| bald_default_cache::home_cache(Path::new(&home)))
        })
        .context("set XDG_CACHE_HOME or HOME to an existing directory to store the embedded LTO helper")?;
    #[cfg(windows)]
    let root = bald_env::get(bald_env::Var::LocalAppData)
        .map(PathBuf::from)
        .context("set LOCALAPPDATA to store the embedded LTO helper")?;
    std::fs::create_dir_all(&root).with_context(|| format!("creating LTO helper cache root {}", root.display()))?;
    let root = root.join("bald");
    create_private(&root)?;
    let root = root.join("lto");
    create_private(&root)?;
    Ok(root)
}

pub fn create_private(path: &Path) -> Result<()> {
    #[cfg_attr(not(unix), expect(unused_mut))]
    let mut builder = std::fs::DirBuilder::new();
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt;
        builder.mode(0o700);
    }
    match builder.create(path) {
        Ok(()) => {}
        Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {}
        Err(error) => {
            return Err(error).with_context(|| format!("creating LTO helper cache {}", path.display()));
        }
    }
    // A symlink is followed only if this user owns it: the directory it
    // names must then pass the same checks a real one does (a cache moved
    // to a `.noindex` directory, say, to keep Spotlight out of it).
    let link = std::fs::symlink_metadata(path)?;
    let metadata = if link.file_type().is_symlink() { std::fs::metadata(path)? } else { link.clone() };
    ensure!(metadata.is_dir(), "LTO helper cache {} is not a directory", path.display());
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let user = nix::unistd::getuid().as_raw();
        ensure!(
            link.uid() == user && metadata.uid() == user && metadata.mode() & 0o022 == 0,
            "LTO helper cache {} must be private to this user",
            path.display()
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    #[cfg(feature = "lto")]
    use super::{HELPER, helper, library, materialize};
    #[cfg(feature = "lto")]
    use bald_dynamic_library::library::DynamicLibrary;
    #[cfg(feature = "lto")]
    use std::ffi::c_char;

    #[cfg(feature = "lto")]
    #[test]
    fn extracts_and_reuses_the_compiled_helper_and_matches_llvm() -> anyhow::Result<()> {
        assert!(helper("LLVM version 0.0.0").unwrap().is_none());
        let directory = tempfile::tempdir().unwrap();
        let paths = std::thread::scope(|scope| {
            let threads: Vec<_> = (0..8).map(|_| scope.spawn(|| materialize(directory.path()).unwrap())).collect();
            threads.into_iter().map(|t| t.join().unwrap()).collect::<Vec<_>>()
        });
        assert!(paths.iter().all(|p| p == &paths[0]));
        let path = &paths[0];
        assert_eq!(std::fs::read(path).unwrap(), HELPER);
        let modified = std::fs::metadata(path).unwrap().modified().unwrap();
        assert_eq!(&materialize(directory.path()).unwrap(), path);
        assert_eq!(std::fs::metadata(path).unwrap().modified().unwrap(), modified);
        let runtime = library()
            .or_else(|| std::env::var_os("BALD_TEST_LTO_LIBRARY").map(std::path::PathBuf::from))
            .expect("set BALD_TEST_LTO_LIBRARY to the target libLTO when testing a cross build");
        let lto = DynamicLibrary::open(&runtime)?;
        let compiled = DynamicLibrary::open(path).unwrap();
        type Identity = unsafe extern "C" fn() -> *const c_char;
        let lto_version = bald_dynamic_library::symbol!(&lto, "lto_get_version", Identity);
        let helper_version = bald_dynamic_library::symbol!(&compiled, "bald_lto_runtime_identity", Identity);
        // SAFETY: both libraries remain loaded and these entry points use this ABI.
        assert_eq!(unsafe { lto_version() }, unsafe { helper_version() });
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn rejects_writable_cache_directories_and_symlinks_to_them() {
        use super::create_private;
        use std::os::unix::fs::{PermissionsExt, symlink};
        let root = tempfile::tempdir().unwrap();
        let shared = root.path().join("shared");
        std::fs::create_dir(&shared).unwrap();
        std::fs::set_permissions(&shared, std::fs::Permissions::from_mode(0o777)).unwrap();
        assert!(create_private(&shared).unwrap_err().to_string().contains("private"));
        let link = root.path().join("link");
        symlink(&shared, &link).unwrap();
        assert!(create_private(&link).unwrap_err().to_string().contains("private"));
        std::fs::write(root.path().join("file"), b"").unwrap();
        symlink(root.path().join("file"), root.path().join("to-file")).unwrap();
        assert!(create_private(&root.path().join("to-file")).unwrap_err().to_string().contains("not a directory"));
        // A cache moved elsewhere (`~/.cache/bald` -> `bald.noindex`) works
        // through the link while the directory it names is private.
        let private = root.path().join("private.noindex");
        create_private(&private).unwrap();
        symlink(&private, root.path().join("bald")).unwrap();
        create_private(&root.path().join("bald")).unwrap();
        create_private(&root.path().join("bald/lto")).unwrap();
        assert!(private.join("lto").is_dir());
    }
}
