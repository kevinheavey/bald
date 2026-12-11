//! One immutable option set per loaded LLVM runtime, shared by every session.
use anyhow::{Context, Result, ensure};
use bald_dynamic_library::library::{self, DynamicLibrary};
use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::{CStr, CString, c_char},
    path::{Path, PathBuf},
};

static OPERATIONS: bald_par::Turnstile = bald_par::Turnstile::new();
static OPTIONS: bald_par::Mutex<BTreeMap<usize, Vec<CString>>> = bald_par::Mutex::new(BTreeMap::new());
static PINNED: bald_par::Mutex<BTreeSet<PathBuf>> = bald_par::Mutex::new(BTreeSet::new());

/// Serialize entry into LLVM's process-global initialization/configuration.
/// LLVM's own parallel code-generation tasks remain enabled within a link:
/// they run on LLVM's threads, not on a Rayon pool, and only another link's
/// LTO waits for the turn (see `bald_par::Turnstile`).
pub fn operation() -> Result<bald_par::Turn<'static>> {
    Ok(OPERATIONS.enter())
}

/// LLVM command-line registries retain addresses in loaded libraries. Keep one
/// loader reference for the process lifetime, including after a Session drops.
pub fn keep_loaded(path: &Path) -> Result<()> {
    let path = path.canonicalize()?;
    PINNED.with(|pinned| {
        if !pinned.contains(&path) {
            // A Unix handle is never closed; this pins the Windows module.
            let _pinned = std::mem::ManuallyDrop::new(DynamicLibrary::open(&path)?);
            pinned.insert(path);
        }
        Ok(())
    })
}

pub struct Runtime {
    identity: usize,
    version: String,
    image: PathBuf,
}
impl Runtime {
    pub(crate) fn read(library: &DynamicLibrary) -> Result<Self> {
        type Version = unsafe extern "C" fn() -> *const c_char;
        let get = bald_dynamic_library::symbol!(library, "lto_get_version", Version);
        // lto_get_version delegates to LTOCodeGenerator::getVersionString. Its
        // static string belongs to the LLVM image, not the libLTO wrapper.
        let value = unsafe { get() };
        ensure!(!value.is_null(), "libLTO returned a null runtime identity");
        Ok(Self {
            identity: value as usize,
            version: unsafe { CStr::from_ptr(value) }.to_str()?.to_owned(),
            image: library::image_path(value.cast())?,
        })
    }
    pub fn version(&self) -> &str {
        &self.version
    }
    pub fn image(&self) -> &Path {
        &self.image
    }
    pub fn check_helper(&self, library: &DynamicLibrary) -> Result<()> {
        type Identity = unsafe extern "C" fn() -> *const c_char;
        let get = bald_dynamic_library::symbol!(library, "bald_lto_runtime_identity", Identity);
        let identity = unsafe { get() };
        if identity as usize != self.identity {
            return Err(HelperMismatch(format!(
                "LLVM helper and libLTO use different loaded runtimes (libLTO: {}, image: {}); matching version strings are insufficient",
                self.version,
                self.image.display()
            ))
            .into());
        }
        Ok(())
    }
    pub(crate) fn configure(&self, library: &DynamicLibrary, path: &Path, args: &[String]) -> Result<()> {
        let _operation = operation()?;
        // Per-link LTO settings must not mutate LLVM's global option parser.
        let values = args
            .iter()
            .filter(|s| !matches!(s.as_str(), "-O0" | "-O1" | "-O2" | "-O3" | "-no-pgo-warn-mismatch"))
            .map(|s| {
                if s.starts_with("-O") || s.starts_with("--O") {
                    return Err(bald_error::invalid_invocation(format!(
                        "invalid LLVM LTO optimization option {s:?}: expected -O0, -O1, -O2 or -O3"
                    )));
                }
                Ok(CString::new(s.as_str())?)
            })
            .collect::<Result<Vec<_>>>()?;
        if bald_execution::embedded() && !values.is_empty() {
            return Err(bald_error::unsupported(
                "LLVM backend command-line options require LinkOptions::with_isolated_linker; their parser may terminate its process",
            ));
        }
        // Looked up before taking the lock: the library handle stays on this thread.
        type Set = unsafe extern "C" fn(*const *const c_char, i32);
        let set = if values.is_empty() {
            None
        } else {
            Some(bald_dynamic_library::symbol!(library, "lto_set_debug_options", Set))
        };
        let identity = self.identity;
        OPTIONS.with(|options| {
            if let Some(previous) = options.get(&identity) {
                ensure!(
                    previous == &values,
                    "LLVM backend options differ from the options already configured in this process; use the same backend options for sessions sharing a runtime"
                );
                return Ok(());
            }
            keep_loaded(path).context("retaining configured LLVM runtime")?;
            if let Some(set) = set {
                let pointers: Vec<_> = values.iter().map(|v| v.as_ptr()).collect();
                unsafe { set(pointers.as_ptr(), pointers.len().try_into()?) };
            }
            options.insert(identity, values);
            Ok(())
        })
    }
}

/// A loadable helper built for a different LLVM than the loaded libLTO.
#[derive(Debug)]
pub struct HelperMismatch(pub String);

impl std::fmt::Display for HelperMismatch {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(&self.0)
    }
}

impl std::error::Error for HelperMismatch {}
