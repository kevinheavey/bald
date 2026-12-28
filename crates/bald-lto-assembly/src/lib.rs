//! Publish LLVMgold's assembly after its successful, process-ending callback.
pub mod combined;
pub mod saved;
pub mod skipped;
use anyhow::{Context, Result};
#[cfg(all(target_os = "linux", target_env = "gnu"))]
use bald_error::implementation::io_context as io_lit;
use bald_error::implementation::{io_context_message, literal, message};
use bald_lto_control::Control;
use std::path::{Path, PathBuf};
use std::sync::{
    Arc,
    atomic::{AtomicBool, Ordering},
};

pub const STATUS_HOOK: bool = cfg!(all(target_os = "linux", target_env = "gnu"));

pub struct Registration(Arc<AtomicBool>);
impl Drop for Registration {
    fn drop(&mut self) {
        self.0.store(false, Ordering::Relaxed);
    }
}

/// No borrowed compiler state survives across the C process-exit boundary.
pub struct Publication {
    pub directory: PathBuf,
    pub files: Vec<(PathBuf, PathBuf)>,
    /// LLVM saved stages are discovered after the backend finishes, then
    /// published with the primary output in the same replacement transaction.
    pub sidecars: Option<(PathBuf, PathBuf)>,
}

enum Backup {
    Missing,
    Prepared(tempfile::TempPath),
    Moved(tempfile::TempPath),
}

struct Replacement {
    target: PathBuf,
    prepared: tempfile::TempPath,
    backup: Backup,
    installed: bool,
}

fn temporary(target: &Path) -> Result<tempfile::TempPath> {
    let parent = target.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
    Ok(tempfile::Builder::new().prefix(".bald-lto-assembly-").tempfile_in(parent)?.into_temp_path())
}

impl Publication {
    /// Staging can rename sources even on failure. Build a fresh plan to retry.
    ///
    /// ```compile_fail,E0382
    /// fn repeat(publication: bald_lto_assembly::Publication) {
    ///     publication.publish().unwrap();
    ///     publication.publish().unwrap();
    /// }
    /// ```
    pub fn publish(self) -> Result<()> {
        self.publish_with(|source, target| std::fs::rename(source, target))
    }

    fn publish_with(self, mut install: impl FnMut(&Path, &Path) -> std::io::Result<()>) -> Result<()> {
        let mut files = self.files;
        if let Some((source, target)) = &self.sidecars {
            let parent = source.parent().context("LTO stage prefix has no directory")?;
            let prefix = source.file_name().and_then(|name| name.to_str()).context("invalid LTO stage prefix")?;
            for entry in std::fs::read_dir(parent)? {
                let entry = entry?;
                let name = entry.file_name();
                let Some(suffix) = name.to_str().and_then(|name| name.strip_prefix(prefix)) else { continue };
                // Stage names are LLVM-owned ASCII suffixes such as
                // .0.0.preopt.bc, .index.bc, and .resolution.txt.
                if suffix.starts_with('.') && entry.file_type()?.is_file() {
                    let mut destination = target.as_os_str().to_owned();
                    destination.push(suffix);
                    files.push((entry.path(), PathBuf::from(destination)));
                }
            }
        }
        let mut replacements = Vec::new();
        // Stage every replacement before touching any existing output. A bad
        // destination or missing directory cannot leave a partially published set.
        for (source, target) in files {
            if !source.is_file() {
                continue;
            }
            let prepared =
                temporary(&target).with_context(|| format!("preparing LTO assembly {}", target.display()))?;
            match std::fs::rename(&source, &prepared) {
                Err(error) if error.kind() == std::io::ErrorKind::CrossesDevices => {
                    std::fs::copy(&source, &prepared)?;
                    std::fs::set_permissions(&prepared, source.metadata()?.permissions())?;
                }
                result => result?,
            }
            let backup = match std::fs::symlink_metadata(&target) {
                Ok(metadata) => {
                    if metadata.is_dir() {
                        return Err(message(format!("LTO assembly target {} is a directory", target.display())));
                    }
                    Backup::Prepared(temporary(&target)?)
                }
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => Backup::Missing,
                Err(error) => return Err(error.into()),
            };
            replacements.push(Replacement { target, prepared, backup, installed: false });
        }
        if replacements.is_empty() {
            return Err(literal("LLVMgold produced no assembly outputs"));
        }
        let result = (|| -> Result<()> {
            for replacement in &mut replacements {
                if let Backup::Prepared(backup) = std::mem::replace(&mut replacement.backup, Backup::Missing) {
                    std::fs::rename(&replacement.target, &backup)?;
                    replacement.backup = Backup::Moved(backup);
                }
            }
            for replacement in &mut replacements {
                install(&replacement.prepared, &replacement.target).map_err(|error| {
                    io_context_message(error, format!("publishing LTO assembly {}", replacement.target.display()))
                })?;
                replacement.installed = true;
            }
            Ok(())
        })();
        if let Err(error) = result {
            let mut recovery = Vec::new();
            for replacement in replacements.into_iter().rev() {
                if replacement.installed {
                    let _ = std::fs::remove_file(&replacement.target);
                }
                if let Backup::Moved(backup) = replacement.backup
                    && std::fs::rename(&backup, &replacement.target).is_err()
                {
                    recovery.push(backup.to_path_buf());
                    // Preserve the recovery copy when rollback permissions fail.
                    std::mem::forget(backup);
                }
            }
            if !recovery.is_empty() {
                return Err(error.context(format!("old assembly retained at {recovery:?}")));
            }
            return Err(error);
        }
        Ok(())
    }
}

/// Which LLD output the host must collect from LLVMgold.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Artifact {
    Default,
    Assembly,
    Bitcode,
    IndexedBitcode,
}

impl Artifact {
    /// Index-only leaves the regular partition available for bitcode.
    pub fn requested(options: &[String], only: bool) -> Self {
        if options.iter().any(|s| Control::is(s, &[bald_lto_control::ControlKind::EmitLlvm])) {
            if only { Self::IndexedBitcode } else { Self::Bitcode }
        } else if !only && options.iter().any(|s| Control::is(s, &[bald_lto_control::ControlKind::EmitAsm])) {
            Self::Assembly
        } else {
            Self::Default
        }
    }

    pub fn standalone(self) -> bool {
        matches!(self, Self::Assembly | Self::Bitcode)
    }
}

/// With index-only, only the regular partition contributes bitcode. LLVMgold
/// still emits an empty module for an all-ThinLTO link without saved stages.
pub enum IndexedBitcode {
    Discard,
    Module,
    SavedStages,
}

impl IndexedBitcode {
    pub fn register(
        self,
        directory: PathBuf,
        prefix: PathBuf,
        target: PathBuf,
        outcome: Option<PathBuf>,
    ) -> Result<Option<Registration>> {
        register_exit(Some((directory, Output::Indexed(self, prefix, target))), outcome)
    }

    pub fn publish(self, prefix: PathBuf, target: PathBuf) -> Result<()> {
        let sidecars = match self {
            Self::Discard => return Ok(()),
            Self::Module => None,
            Self::SavedStages => {
                // The opt hook runs only for a regular partition. Use its
                // fresh output, never a leftover stage beside the destination.
                let opt = prefix.with_extension("0.4.opt.bc");
                if opt.try_exists()? {
                    std::fs::copy(opt, &prefix)?;
                }
                // LLVMgold continued through native codegen. LLD stops at opt.
                for ext in ["0.5.precodegen.bc", "lto.o"] {
                    let path = prefix.with_extension(ext);
                    if path.try_exists()? {
                        std::fs::remove_file(path)?;
                    }
                }
                Some((prefix.clone(), target.clone()))
            }
        };
        Publication { directory: PathBuf::new(), files: vec![(prefix, target)], sidecars }.publish()
    }
}

#[cfg_attr(not(all(target_os = "linux", target_env = "gnu")), allow(dead_code))]
enum Output {
    Files(Publication),
    Indexed(IndexedBitcode, PathBuf, PathBuf),
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
impl Output {
    fn publish(self) -> Result<()> {
        match self {
            Self::Files(files) => files.publish(),
            Self::Indexed(mode, prefix, target) => mode.publish(prefix, target),
        }
    }
}

/// Publish staged files before reporting a successful one-shot LLVMgold exit
/// to `outcome` ([`bald_env::isolated`]).
pub fn register(mut publication: Publication, outcome: Option<PathBuf>) -> Result<Option<Registration>> {
    register_exit(Some((std::mem::take(&mut publication.directory), Output::Files(publication))), outcome)
}

/// Report a successful one-shot LLVMgold exit that publishes its own files.
pub fn register_completion(outcome: PathBuf) -> Result<Option<Registration>> {
    register_exit(None, Some(outcome))
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn register_exit(publication: Option<(PathBuf, Output)>, outcome: Option<PathBuf>) -> Result<Option<Registration>> {
    use std::ffi::{c_int, c_void};
    unsafe extern "C" {
        fn on_exit(callback: unsafe extern "C" fn(c_int, *mut c_void), argument: *mut c_void) -> c_int;
    }
    struct Completion {
        publication: Option<(PathBuf, Output)>,
        outcome: Option<PathBuf>,
        active: Arc<AtomicBool>,
    }
    unsafe extern "C" fn complete(status: c_int, argument: *mut c_void) {
        let result = std::panic::catch_unwind(|| {
            // SAFETY: registration transfers this sole owned Box to the hook.
            let completion = unsafe { Box::from_raw(argument.cast::<Completion>()) };
            let finished = status == 0 && completion.active.load(Ordering::Relaxed);
            if let Some((directory, publication)) = completion.publication {
                let result = if finished { publication.publish() } else { Ok(()) };
                let _ = std::fs::remove_dir_all(directory);
                result?;
            }
            if finished {
                bald_env::isolated::complete(completion.outcome.as_deref())?;
            }
            Ok::<_, anyhow::Error>(())
        });
        if !matches!(result, Ok(Ok(()))) {
            let message = match result {
                Ok(Err(error)) => format!("bald: cannot finish LTO output: {error:#}\n"),
                Err(_) => "bald: panic while finishing LTO output\n".to_owned(),
                Ok(Ok(())) => unreachable!(),
            };
            // One best-effort write without acquiring the Rust stderr lock.
            let _ = rustix::io::write(rustix::stdio::stderr(), message.as_bytes());
            // Bypass remaining exit callbacks after failed publication.
            bald_process_lifetime::unix::exit_now(1);
        }
    }
    if let Some((directory, _)) = &publication {
        bald_process_lifetime::unix::stage_directory(directory.clone());
    }
    let active = Arc::new(AtomicBool::new(true));
    let argument = Box::into_raw(Box::new(Completion { publication, outcome, active: active.clone() }));
    // SAFETY: glibc retains the owned context until complete receives it once.
    let status = unsafe { on_exit(complete, argument.cast()) };
    if status != 0 {
        // SAFETY: failed registration retains ownership in this call.
        unsafe {
            drop(Box::from_raw(argument));
        }
        return Err(std::io::Error::last_os_error()).map_err(|error| io_lit(error, "registering LLVMgold completion"));
    }
    Ok(Some(Registration(active)))
}

/// Other hosts retain the isolated worker compatibility path.
#[cfg(not(all(target_os = "linux", target_env = "gnu")))]
fn register_exit(_publication: Option<(PathBuf, Output)>, _outcome: Option<PathBuf>) -> Result<Option<Registration>> {
    Ok(None)
}

/// Select direct full-LTO assembly output after all option guards succeed.
pub fn direct_output<'a>(
    options: &mut Vec<String>,
    output: &'a std::path::Path,
    save_temps: bool,
    isolated: bool,
    full_lto: impl FnOnce() -> bool,
) -> std::borrow::Cow<'a, std::path::Path> {
    if options.iter().any(|option| Control::is(option, &[bald_lto_control::ControlKind::EmitAsm]))
        && (STATUS_HOOK || !isolated)
        && !save_temps
        && !options.iter().any(|option| {
            option.starts_with("thinlto-index-only")
                || Control::is(option, &[bald_lto_control::ControlKind::EmitIndexFiles])
                || option.strip_prefix("lto-partitions=").is_some_and(|count| count != "1")
        })
        && full_lto()
    {
        options.retain(|option| {
            !Control::is(option, &[bald_lto_control::ControlKind::EmitAsm]) && !option.starts_with("obj-path=")
        });
        options.push("emit-asm".to_owned());
        let mut assembly = output.as_os_str().to_owned();
        assembly.push(".lto.s");
        return std::borrow::Cow::Owned(assembly.into());
    }
    std::borrow::Cow::Borrowed(output)
}

#[cfg(test)]
mod tests {
    use super::Publication;

    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    #[test]
    fn exit_hook_reports_failed_publication_before_terminating() {
        use std::os::unix::process::CommandExt as _;
        const CHILD: &str = "bald-test-empty-publication";
        if std::env::args_os().next().is_some_and(|arg| arg == CHILD) {
            let directory = tempfile::tempdir().unwrap().keep();
            let empty = Publication { directory, files: Vec::new(), sidecars: None };
            let _active = super::register(empty, None).unwrap().unwrap();
            // Model a plugin calling exit while the registration is live.
            std::process::exit(0);
        }
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .arg0(CHILD)
            .args(["--exact", "tests::exit_hook_reports_failed_publication_before_terminating"])
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1));
        let diagnostic = String::from_utf8_lossy(&output.stderr);
        assert!(diagnostic.contains("cannot finish LTO output: LLVMgold produced no assembly outputs"), "{diagnostic}");
    }

    /// A plugin's fatal message runs no exit hook.
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    #[test]
    fn abandoning_the_process_removes_the_staged_directory() {
        const CHILD: &str = "BALD_TEST_ABANDONED_DIRECTORY";
        if let Some(directory) = std::env::var_os(CHILD) {
            let staged = Publication { directory: directory.into(), files: Vec::new(), sidecars: None };
            let _active = super::register(staged, None).unwrap().unwrap();
            bald_process_lifetime::unix::abandon(3);
        }
        let directory = tempfile::tempdir().unwrap();
        let staged = directory.path().join("staged");
        std::fs::create_dir(&staged).unwrap();
        std::fs::write(staged.join("part.s"), b"assembly").unwrap();
        let status = std::process::Command::new(std::env::current_exe().unwrap())
            .env(CHILD, &staged)
            .args(["--exact", "tests::abandoning_the_process_removes_the_staged_directory"])
            .output()
            .unwrap()
            .status;
        assert_eq!(status.code(), Some(3));
        assert!(!staged.exists());
    }

    #[test]
    fn install_failure_restores_every_previous_output() {
        for failing in 1..=2 {
            let directory = tempfile::tempdir().unwrap();
            let mut files = Vec::new();
            for index in 0..2 {
                let source = directory.path().join(format!("new{index}"));
                let target = directory.path().join(format!("old{index}"));
                std::fs::write(&source, b"new").unwrap();
                std::fs::write(&target, b"old").unwrap();
                files.push((source, target));
            }
            let publication = Publication { directory: directory.path().to_owned(), files, sidecars: None };
            let mut installs = 0;
            let result = publication.publish_with(|source, target| {
                installs += 1;
                if installs == failing {
                    return Err(std::io::ErrorKind::PermissionDenied.into());
                }
                std::fs::rename(source, target)
            });
            let error = result.unwrap_err();
            assert_eq!(error.chain().count(), 2);
            assert_eq!(error.downcast_ref::<std::io::Error>().unwrap().kind(), std::io::ErrorKind::PermissionDenied);
            assert_eq!(
                error.downcast_ref::<String>().unwrap(),
                &format!("publishing LTO assembly {}", directory.path().join(format!("old{}", failing - 1)).display())
            );
            for index in 0..2 {
                let target = directory.path().join(format!("old{index}"));
                assert_eq!(std::fs::read(target).unwrap(), b"old");
            }
        }
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn copy_across_devices_preserves_the_source() {
        use std::os::unix::fs::MetadataExt;
        let directory = tempfile::tempdir().unwrap();
        let Ok(other) = tempfile::tempdir_in("/dev/shm") else { return };
        if directory.path().metadata().unwrap().dev() == other.path().metadata().unwrap().dev() {
            return;
        }
        let source = directory.path().join("source");
        let target = other.path().join("target");
        std::fs::write(&source, b"new").unwrap();
        Publication {
            directory: directory.path().to_owned(),
            files: vec![(source.clone(), target.clone())],
            sidecars: None,
        }
        .publish()
        .unwrap();
        assert_eq!(std::fs::read(source).unwrap(), b"new");
        assert_eq!(std::fs::read(target).unwrap(), b"new");
    }

    #[test]
    fn rejected_publication_preserves_literal_and_owned_payloads() {
        let directory = tempfile::tempdir().unwrap();
        let publication = Publication { directory: directory.path().to_owned(), files: Vec::new(), sidecars: None };
        let error = publication.publish().unwrap_err();
        assert_eq!(error.chain().count(), 1);
        assert_eq!(error.downcast_ref::<&str>(), Some(&"LLVMgold produced no assembly outputs"));
        let source = directory.path().join("input.s");
        std::fs::write(&source, b"assembly").unwrap();
        let publication = Publication {
            directory: directory.path().to_owned(),
            files: vec![(source, directory.path().to_owned())],
            sidecars: None,
        };
        let error = publication.publish().unwrap_err();
        assert_eq!(error.chain().count(), 1);
        assert_eq!(
            error.downcast_ref::<String>(),
            Some(&format!("LTO assembly target {} is a directory", directory.path().display()))
        );
    }
}
