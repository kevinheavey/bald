//! Which files a Linux x86-64 link looks for, worked out from the final linker's argv before
//! the link. This is for `bald-validate-capture`, since no linker reports the names that it
//! looked for in vain. Nothing here judges the link: the Lean linker searches again.
//!
//! The caller supplies the actual argv[0] spelling, the absolute working directory, unchanged
//! files and an environment without linker settings. Only explicit search directories count.
#![forbid(unsafe_code)]

mod files;
mod gcc;
mod options;
mod paths;
mod response;
mod script;
mod search;

use files::Files;
use std::path::{Path, PathBuf};
use std::{ffi::OsString, io, sync::Arc};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Driver {
    Gnu,
    Lld,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct State {
    pub static_only: bool,
    pub whole_archive: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Input {
    pub path: PathBuf,
    pub bytes: Arc<[u8]>,
    /// External member bytes in archive order, including repeated members.
    pub thin: Vec<Arc<[u8]>>,
    pub state: State,
    pub group: Option<usize>,
    /// All higher-priority candidates in library or script search order.
    pub missing: Vec<PathBuf>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Script {
    /// Keep the script's snapshot and the search that selected it.
    pub file: Input,
    /// Its expansion, including nested scripts, in Invocation::inputs.
    pub inputs: std::ops::Range<usize>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Invocation {
    pub cwd: PathBuf,
    /// Includes the spelling of argv[0], even when the driver was a symlink.
    pub argv: Vec<OsString>,
    pub driver: Driver,
    /// Arguments after the driver and any leading --flavor selection.
    pub expanded: Vec<String>,
    pub responses: Vec<(PathBuf, Arc<[u8]>)>,
    pub directories: Vec<PathBuf>,
    /// One record per occurrence. Never deduplicate arguments by file name.
    pub inputs: Vec<Input>,
    /// The layout script, then implicit ones in first-visit order for each occurrence.
    pub scripts: Vec<Script>,
    pub version_script: Option<(PathBuf, Arc<[u8]>)>,
    pub output: PathBuf,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Unsupported(String),
    Io(String),
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Unsupported(s) => write!(f, "unsupported: {s}"),
            Self::Io(s) => f.write_str(s),
        }
    }
}

impl std::error::Error for Error {}

impl From<io::Error> for Error {
    fn from(error: io::Error) -> Self {
        Self::Io(error.to_string())
    }
}

impl From<String> for Error {
    fn from(reason: String) -> Self {
        Self::Unsupported(reason)
    }
}

/// Follow the lookups, with `read` as the only source of files. It returns
/// ErrorKind::NotFound only for an observed absence. An unrecorded candidate
/// must be another error, since it might have won the search. No output is opened.
pub fn lookups<B: Into<Arc<[u8]>>>(
    cwd: &Path,
    argv: &[OsString],
    mut read: impl FnMut(&Path) -> io::Result<B>,
) -> Result<Invocation, Error> {
    if !cwd.is_absolute() {
        return Err(Error::Unsupported("expected an absolute working directory".into()));
    }
    let mut lookup = |path: &Path| read(path).map(Into::into);
    let mut files = Files::new(&mut lookup);
    let (gnu, args) = response::gnu_driver(argv)?;
    let driver = if gnu { Driver::Gnu } else { Driver::Lld };
    let mut responses = Vec::new();
    let expanded = response::expand(cwd, args, &mut responses, |path| files.require(path).map_err(Error::from))?;
    let mut flags = gcc::parse(driver, &expanded, &mut files)?;
    let paths = paths::Paths { cwd, chroot: flags.chroot, sysroot: flags.sysroot, gnu };
    let version_script = if let Some(name) = flags.version_script {
        let path = paths.physical(Path::new(name));
        let bytes = files.require(&path)?;
        Some((path, bytes))
    } else {
        None
    };
    let mut directories = flags.directories.iter().map(|dir| paths.expand(dir, true)).collect::<Vec<_>>();
    let (inputs, scripts) = script::discover(paths, &mut directories, &mut flags, &mut files)?;
    Ok(Invocation {
        cwd: cwd.into(),
        argv: argv.into(),
        driver,
        responses,
        directories: directories.iter().map(|dir| paths.physical(dir)).collect(),
        inputs,
        scripts,
        version_script,
        output: paths.physical(Path::new(flags.output.unwrap_or("a.out"))),
        expanded,
    })
}
