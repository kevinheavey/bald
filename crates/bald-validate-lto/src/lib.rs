//! Check a narrow LLVM save-temps bundle. The ordered bitcode files,
//! compiler and generated native objects are the trusted compiler boundary.
//! Verify symbol resolution and the native link, never code generation.
//! No plugins, compiler libraries or subprocesses execute here.
#![forbid(unsafe_code)]

use bald_validate_bitcode::{self as bitcode, Stage};
pub mod driver;
mod resolution;

use bald_validate::{Coverage as Native, Error, Error::Unsupported, Options};
use std::collections::BTreeSet;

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
    pub native: Native,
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
    /// Native static link options. No dynamic, ICF or incremental links.
    pub native: Options<'a>,
}

/// Accept one native entry followed by ordered direct bitcode objects.
/// Supply one generated object for full LTO, or one per module in ThinLTO
/// input order. Capture these and the resolution file from the same
/// successful link in a fresh directory.
pub fn validate(
    mode: Mode,
    entry: &[u8],
    files: &[(&str, &[u8])],
    recorded: &[u8],
    objects: &[&[u8]],
    image: &[u8],
) -> Result<Coverage, Error> {
    validate_with(Request::default(), mode, entry, files, recorded, objects, image)
}

/// Check a declared plugin and native-link profile. The compiler's saved
/// objects and function bodies remain trusted inputs to this check.
pub fn validate_with(
    request: Request<'_>,
    mode: Mode,
    entry: &[u8],
    files: &[(&str, &[u8])],
    recorded: &[u8],
    objects: &[&[u8]],
    image: &[u8],
) -> Result<Coverage, Error> {
    let options = request.native;
    if options.pie.is_some()
        || options.reserved
        || options.replaced
        || options.icf.is_some()
        || !options.keep_unique.is_empty()
        || mode == Mode::Full && request.post_import.is_some()
    {
        return Err(Unsupported("incompatible LTO link options".into()));
    }
    if files.is_empty() || objects.len() != if mode == Mode::Full { 1 } else { files.len() } {
        return Err(Unsupported("wrong number of LTO modules or generated objects".into()));
    }
    let modules = read_modules(files, mode)?;
    let scope = resolution::Scope::new(&[entry], &modules, false)?;
    let resolutions = scope.decisions(request.producer, files, &modules, recorded)?;
    let imports = request.post_import.map(|saved| scope.imports(&modules, saved)).transpose()?;
    scope.generated(mode, &modules, objects)?;
    let mut native = vec![entry];
    native.extend_from_slice(objects);
    let native = bald_validate::validate(&options, &native, image)?;
    Ok(Coverage {
        modules: modules.len(),
        resolutions,
        prevailing: scope.prevailing(),
        imports,
        native_objects: objects.len(),
        native,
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
