//! Check a narrow LLVM save-temps bundle. The ordered bitcode files,
//! compiler and generated native objects are the trusted compiler boundary.
//! Verify symbol resolution, never code generation. The native link of the
//! generated objects is for `LinkReferenceCompare` (clanker-docs/system-link.md).
//! No plugins, compiler libraries or subprocesses execute here.
#![forbid(unsafe_code)]

use bald_validate_bitcode::{self as bitcode, Stage};
pub mod driver;
mod native;
mod resolution;

use Error::Unsupported;
use std::collections::BTreeSet;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Error {
    /// The linker or the compiler did something else than the inputs ask for.
    Contradiction(String),
    Unsupported(String),
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Contradiction(s) => write!(f, "contradiction: {s}"),
            Unsupported(s) => write!(f, "unsupported: {s}"),
        }
    }
}

impl std::error::Error for Error {}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    Full,
    Thin,
}

impl Mode {
    fn stage(self) -> Stage {
        match self {
            Self::Full => Stage::Full,
            Self::Thin => Stage::Thin,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Coverage {
    pub modules: usize,
    pub resolutions: usize,
    pub prevailing: usize,
    /// Imported available_externally definitions, when post-import
    /// bitcode was supplied and checked.
    pub imports: Option<usize>,
    pub native_objects: usize,
}

/// Choose the save-temps convention before inspecting the resolution
/// transcript. Different producers use different non-prevailing flags.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Producer {
    #[default]
    Bald,
    Lld18,
}

#[derive(Clone, Copy, Debug, Default)]
pub struct Request<'a> {
    pub producer: Producer,
    /// Optional ordered .3.import.bc snapshots from the same ThinLTO run.
    pub post_import: Option<&'a [&'a [u8]]>,
}

/// Accept one native entry followed by ordered direct bitcode objects.
/// Supply one generated object for full LTO, or one per module in ThinLTO
/// input order. Capture these and the resolution file from the same
/// successful link in a fresh directory.
pub fn validate(
    request: Request<'_>,
    mode: Mode,
    entry: &[u8],
    files: &[(&str, &[u8])],
    recorded: &[u8],
    objects: &[&[u8]],
) -> Result<Coverage, Error> {
    if mode == Mode::Full && request.post_import.is_some() {
        return Err(Unsupported("post-import modules of full LTO".into()));
    }
    if files.is_empty() || objects.len() != if mode == Mode::Full { 1 } else { files.len() } {
        return Err(Unsupported("wrong number of LTO modules or generated objects".into()));
    }
    let modules = read_modules(files, mode)?;
    let scope = resolution::Scope::new(&[entry], &modules, false)?;
    let resolutions = scope.decisions(request.producer, files, &modules, recorded)?;
    let imports = request.post_import.map(|saved| scope.imports(&modules, saved)).transpose()?;
    scope.generated(mode, &modules, objects)?;
    Ok(Coverage {
        modules: modules.len(),
        resolutions,
        prevailing: scope.prevailing(),
        imports,
        native_objects: objects.len(),
    })
}

fn read_modules<'a>(files: &[(&str, &'a [u8])], mode: Mode) -> Result<Vec<bitcode::Module<'a>>, Error> {
    let mut paths = BTreeSet::new();
    let mut modules = Vec::new();
    for &(file, bytes) in files {
        if file.is_empty() || file.contains([',', '\n', '\r', '\0']) || !paths.insert(file) {
            return Err(Unsupported("invalid or duplicate LTO input name".into()));
        }
        modules.push(bitcode::read(bytes, mode.stage()).map_err(|e| Unsupported(format!("{file}: {e}")))?);
    }
    for ((path, _), module) in files.iter().zip(&modules).skip(1) {
        if module.producer != modules[0].producer {
            return Err(Unsupported(format!(
                "mixed LLVM producers: {} ({}) and {path} ({})",
                files[0].0,
                String::from_utf8_lossy(modules[0].producer),
                String::from_utf8_lossy(module.producer)
            )));
        }
    }
    Ok(modules)
}
