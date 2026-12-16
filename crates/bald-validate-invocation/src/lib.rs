//! Derive a Bald Linux x86-64 link from the final linker's argv, before
//! inspecting its output. The caller supplies its actual argv[0] spelling,
//! absolute working directory, unchanged files and a controlled environment
//! with no linker overrides. Only explicit search directories are in scope.
#![forbid(unsafe_code)]

mod gcc;
mod options;
mod script;
mod search;

use bald_validate_paths::{files::Files, response};
use std::path::{Path, PathBuf};
use std::{ffi::OsString, io, sync::Arc};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Driver {
    Gnu,
    Lld,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Symbolic {
    All,
    Functions,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Icf {
    Safe,
    All,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HashStyle {
    Gnu,
    Sysv,
    Both,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct State {
    pub static_only: bool,
    pub whole_archive: bool,
    pub as_needed: bool,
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
pub struct GccPlugin {
    pub plugin: (PathBuf, Arc<[u8]>),
    pub wrapper: (PathBuf, Arc<[u8]>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Invocation {
    /// Requires native objects throughout, including unused archive members.
    pub gcc_plugin: Option<GccPlugin>,
    /// A plugin has already supplied the checked backend object stream.
    /// Reject further claimable objects, even in unselected archive members.
    pub require_native: bool,
    pub cwd: PathBuf,
    /// Includes the spelling of argv[0], even when the driver was a symlink.
    pub argv: Vec<OsString>,
    pub driver: Driver,
    /// Arguments after the driver and any leading --flavor selection.
    pub expanded: Vec<String>,
    pub responses: Vec<(PathBuf, Arc<[u8]>)>,
    pub sysroot: Option<PathBuf>,
    pub directories: Vec<PathBuf>,
    /// One record per occurrence. Never deduplicate arguments by file name.
    pub inputs: Vec<Input>,
    pub symbols: bald_validate_paths::symbols::Rules,
    pub placement: bald_validate_paths::placement::Placement,
    /// Implicit scripts, in first-visit order for each occurrence.
    pub scripts: Vec<Script>,
    pub output: PathBuf,
    pub entry: Option<String>,
    pub gc_sections: bool,
    pub stripped: bool,
    pub emit_relocs: bool,
    pub relocatable: bool,
    pub icf: Option<Icf>,
    pub keep_unique: Vec<String>,
    /// Neither flag is true if the command left layout policy implicit.
    pub no_incremental: bool,
    pub incremental: bool,
    pub build_id: bald_validate_build_id::BuildId,
    pub pie: bool,
    pub shared: bool,
    pub symbolic: Option<Symbolic>,
    pub hash_style: Option<HashStyle>,
    /// Literal loader search entries. Do not expand $ORIGIN or rebase absolute entries.
    pub rpath: Option<String>,
    pub legacy_rpath: bool,
    pub relr: bool,
    pub execstack: Option<bool>,
    pub eh_frame_hdr: bool,
    pub interpreter: Option<String>,
    pub soname: Option<String>,
    pub version_script: Option<(PathBuf, Arc<[u8]>)>,
    /// Flags whose checks require the image, or are inventory-only.
    /// Preserved in the capture manifest for exact replay.
    pub unchecked: Vec<String>,
}

pub fn compression(flag: &str) -> Option<&str> {
    flag.strip_prefix("--compress-debug-sections=").filter(|s| matches!(*s, "zlib" | "zstd" | "none"))
}

impl Invocation {
    /// Explicit GNU static CRT links only. The caller must also prove the
    /// selected objects contain the startup records for this layout.
    pub fn incremental_crt(&self) -> bool {
        self.incremental
            && !self.no_incremental
            && self.driver == Driver::Gnu
            && self.eh_frame_hdr
            && !self.relocatable
            && !self.pie
            && !self.shared
            && !self.emit_relocs
            && self.inputs.iter().all(|i| i.state.static_only)
            && !self.uses_dsos()
    }

    /// Compiler-driven PIEs and shared libraries with packed text and reserved loader tables.
    pub fn incremental_client(&self) -> bool {
        self.incremental
            && !self.no_incremental
            && self.driver == Driver::Gnu
            && self.eh_frame_hdr
            && !self.stripped
            && (self.pie && !self.shared && self.interpreter.is_some()
                || self.shared
                    && !self.pie
                    && self.interpreter.is_none()
                    && self.entry.is_none()
                    && (self.soname.is_some() || self.version_script.is_some()))
            && self.uses_dsos()
    }

    pub fn uses_dsos(&self) -> bool {
        self.inputs.iter().any(|file| file.bytes.starts_with(b"\x7fELF") && file.bytes.get(16..18) == Some(&[3, 0]))
    }

    pub fn export_dynamic(&self) -> bool {
        let flags = ["--export-dynamic", "-E", "--no-export-dynamic"];
        self.unchecked.iter().rfind(|s| flags.contains(&s.as_str())).is_some_and(|s| s != "--no-export-dynamic")
    }

    /// Candidate for the anonymous Rust plugin profile. The input checker
    /// still has to prove the exact script and both export definitions.
    pub fn plugin(&self) -> bool {
        self.shared
            && self.soname.is_none()
            && self.version_script.is_some()
            && self.driver == Driver::Gnu
            && self.gc_sections
            && (self.no_incremental || self.incremental_client())
            && self.unchecked.iter().any(|f| f == "--no-undefined-version")
    }

    pub fn checkable_options(&self) -> bool {
        self.check_options().is_ok()
    }

    pub fn check_options(&self) -> Result<(), String> {
        self.symbols.standalone(self.shared, self.pie, self.uses_dsos(), self.relocatable, self.emit_relocs)?;
        let archives = self.inputs.iter().any(|i| !i.bytes.starts_with(b"\x7fELF"));
        if !self.symbols.roots.is_empty() && self.uses_dsos() && archives {
            return Err("forced dynamic reference with an archive".into());
        }
        if self.symbolic.is_some() && (!self.shared || self.uses_dsos()) {
            return Err("symbolic binding requires a standalone shared library".into());
        }
        if !self.placement.is_empty()
            && (!self.no_incremental
                || self.shared
                || self.pie && !self.placement.addresses_only()
                || self.placement.discard_all && self.emit_relocs
                || self.relocatable
                || self.uses_dsos()
                || self.placement.defines_symbols() && (self.stripped || archives))
        {
            return Err(format!(
                "unsupported placement {:?} for PIE={}, shared={}, incremental={}",
                self.placement, self.pie, self.shared, !self.no_incremental
            ));
        }
        if self.relr && !self.pie && !(self.shared && self.uses_dsos()) {
            return Err("expected PIE or hosted library for RELR".into());
        }
        if self.rpath.is_some() && !self.uses_dsos() {
            return Err("runtime search path without shared library inputs".into());
        }
        let executable = !self.shared && !self.relocatable;
        let hosted = executable && self.interpreter.is_some() && self.uses_dsos();
        let scripted = hosted && self.no_incremental && self.export_dynamic() && self.driver == Driver::Lld;
        if !self.shared && self.version_script.is_some() && !scripted {
            return Err("expected a hosted LLD executable with --export-dynamic".into());
        }
        // Static mapping checks the protected prefix and PT_GNU_RELRO even with reserved space.
        let relro_only = self.unchecked.iter().all(|flag| flag == "-z relro");
        let standalone = executable && !self.uses_dsos() && (self.incremental || self.no_incremental);
        if self.unchecked.is_empty()
            || !self.relocatable
                && self.unchecked.iter().all(|s| {
                    compression(s).is_some()
                        || standalone && matches!(s.as_str(), "--relax" | "--no-relax" | "--strip-debug")
                })
            || relro_only && !self.relocatable && self.incremental_crt()
            || (self.no_incremental || self.incremental_client())
                && (!self.shared || (self.soname.is_some() || self.plugin()) && self.uses_dsos())
                && (!self.pie || self.interpreter.is_some() && self.uses_dsos())
                && self.unchecked.iter().all(|flag| {
                    matches!(flag.as_str(), "-z relro" | "-z now" | "-z lazy" | "-O1")
                        || !self.relocatable && compression(flag).is_some()
                        || executable && self.no_incremental && matches!(flag.as_str(), "--relax" | "--no-relax")
                        || self.uses_dsos() && matches!(flag.as_str(), "-z text" | "-z nocopyreloc")
                        || self.plugin() && flag == "--no-undefined-version"
                        || hosted && self.version_script.is_some() && flag == "--undefined-version"
                        || flag == "--strip-debug"
                            && (self.plugin()
                                || self.uses_dsos()
                                    && (self.interpreter.is_some() || self.shared && self.no_incremental))
                        || (flag.starts_with("--export-dynamic-symbol=")
                            || matches!(flag.as_str(), "--export-dynamic" | "-E" | "--no-export-dynamic"))
                            && hosted
                })
        {
            Ok(())
        } else if relro_only && !self.incremental && !self.no_incremental && !self.shared && !self.relocatable {
            Err(format!("expected an explicit executable layout to check {:?}", self.unchecked))
        } else {
            Err(format!("output options {:?}", self.unchecked))
        }
    }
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

/// Snapshot the linker's inputs and search failures. No output is opened.
pub fn capture(cwd: &Path, argv: &[OsString]) -> Result<Invocation, Error> {
    capture_with(cwd, argv, |path| {
        if !path.metadata()?.is_file() {
            return Err(io::Error::other("expected a regular file"));
        }
        std::fs::read(path)
    })
}

/// Use an immutable snapshot instead of the host filesystem. Return
/// ErrorKind::NotFound only for an observed absence. An unrecorded candidate
/// must be an error, since it might have won the search.
pub fn capture_with(
    cwd: &Path,
    argv: &[OsString],
    read: impl FnMut(&Path) -> io::Result<Vec<u8>>,
) -> Result<Invocation, Error> {
    let cmd = inventory_with(cwd, argv, read)?;
    cmd.check_options()?;
    Ok(cmd)
}

/// Resolve the same inputs while retaining additional output-only switches
/// used by compiler drivers. For capture surveys only. Check the returned
/// invocation with Invocation::checkable_options before validation.
pub fn inventory_with<B: Into<Arc<[u8]>>>(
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
    let (mut flags, gcc_plugin) = gcc::parse(driver, &expanded, &mut files)?;
    let paths =
        bald_validate_paths::Paths { cwd, chroot: flags.chroot, sysroot: flags.sysroot, gnu: driver == Driver::Gnu };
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
        gcc_plugin,
        require_native: false,
        cwd: cwd.into(),
        argv: argv.into(),
        driver,
        responses,
        sysroot: flags.sysroot.map(PathBuf::from),
        directories: directories.iter().map(|dir| paths.physical(dir)).collect(),
        inputs,
        scripts,
        symbols: flags.symbols,
        placement: flags.placement,
        output: paths.physical(Path::new(flags.output.unwrap_or("a.out"))),
        entry: flags.entry.map(String::from),
        gc_sections: flags.gc_sections,
        stripped: flags.stripped,
        emit_relocs: flags.emit_relocs,
        relocatable: flags.relocatable,
        icf: flags.icf,
        keep_unique: flags.keep_unique,
        no_incremental: flags.incremental == Some(false),
        incremental: flags.incremental == Some(true),
        build_id: flags.build_id,
        pie: flags.pie,
        shared: flags.shared,
        symbolic: flags.symbolic,
        hash_style: flags.hash_style,
        rpath: paths.runtime(&flags.rpath).map_err(Error::Unsupported)?,
        legacy_rpath: flags.legacy_rpath,
        relr: flags.relr,
        execstack: flags.execstack,
        eh_frame_hdr: flags.eh_frame_hdr,
        interpreter: flags.interpreter.map(String::from),
        soname: flags.soname.map(String::from),
        version_script,
        unchecked: flags.unchecked,
        expanded,
    })
}

/// Stable across archive size changes. The argument position separates
/// repeated files and the physical ordinal separates duplicate names.
#[derive(PartialEq, Eq)]
pub struct Origin {
    pub path: PathBuf,
    pub position: usize,
    pub member: Option<(usize, Vec<u8>, bool)>,
}

/// Hosted input occurrences. The caller must validate the dynamic
/// providers, as-needed decisions, interpreter and output options separately.
pub struct DynamicInputs<'a> {
    pub owners: Vec<Origin>,
    pub objects: Vec<&'a [u8]>,
    pub dsos: Vec<&'a Input>,
}

fn archive_arguments(cmd: &Invocation) -> (bald_validate_archive::Mode, Vec<bald_validate_archive::Input<'_>>) {
    use bald_validate_archive::{Input as Argument, Mode};
    let mode = match cmd.driver {
        Driver::Gnu if cmd.relocatable => Mode::PartialGnu,
        Driver::Gnu => Mode::BaldGnu,
        Driver::Lld => Mode::BaldLld,
    };
    let files: Vec<_> = cmd
        .inputs
        .iter()
        .map(|arg| Argument {
            bytes: &arg.bytes,
            native_only: cmd.require_native || cmd.gcc_plugin.is_some(),
            thin: &arg.thin,
            group: arg.group,
            whole_archive: arg.state.whole_archive,
        })
        .collect();
    (mode, files)
}

pub fn select_static(cmd: &Invocation) -> Result<Vec<&[u8]>, bald_validate_archive::Error> {
    if cmd.uses_dsos() {
        return Err(bald_validate_archive::Error::Unsupported("shared input in static link".into()));
    }
    Ok(select_with_origins(cmd)?.objects)
}

/// Split after script expansion. Never use DT_NEEDED to select inputs.
pub fn select_dynamic(cmd: &Invocation) -> Result<DynamicInputs<'_>, bald_validate_archive::Error> {
    use bald_validate_archive::{Error::Unsupported, dynamic};
    if !cmd.checkable_options() || cmd.shared && cmd.entry.is_some() {
        return Err(Unsupported("expected a hosted link with checkable input options".into()));
    }
    let (mode, files) = archive_arguments(cmd);
    let dso = |a: &Input| a.bytes.starts_with(b"\x7fELF") && a.bytes.get(16..18) == Some(&[3, 0]);
    let entry = (!cmd.shared).then(|| cmd.entry.as_deref().unwrap_or("_start").as_bytes());
    // A wrapped demand may name a different provider from the original.
    // Keep those demands in the ordered archive simulation.
    let wraps = cmd.symbols.wrappers().next().is_some();
    let eager = !cmd.shared && !wraps && cmd.inputs.iter().all(|a| !a.state.as_needed || !dso(a));
    let selected = dynamic::select_with(mode, &files, entry, eager, wraps.then_some(&cmd.symbols))?;
    attributed(cmd, selected)
}

/// Retain source identity even for duplicate object names or repeated
/// archives. Selection still happens before inspecting the output.
pub fn select_with_origins(cmd: &Invocation) -> Result<DynamicInputs<'_>, bald_validate_archive::Error> {
    if cmd.uses_dsos() {
        return select_dynamic(cmd);
    }
    let (mode, files) = archive_arguments(cmd);
    let entry = cmd.entry.as_deref().or((!cmd.shared && !cmd.relocatable).then_some("_start"));
    let selected = bald_validate_archive::attributed_with(mode, &files, entry.map(str::as_bytes), Some(&cmd.symbols))?;
    attributed(cmd, selected)
}

fn attributed<'a>(
    cmd: &'a Invocation,
    selected: bald_validate_archive::dynamic::Selection<'a>,
) -> Result<DynamicInputs<'a>, bald_validate_archive::Error> {
    let dsos: Vec<_> = selected.shared.iter().map(|&i| &cmd.inputs[i]).collect();
    if dsos.iter().any(|arg| arg.state.static_only) {
        return Err(bald_validate_archive::Error::Unsupported("shared object in static search mode".into()));
    }
    let owners = selected
        .owners
        .into_iter()
        .map(|(position, member)| Origin {
            path: cmd.inputs[position].path.clone(),
            position,
            member: member.map(|m| (m.index, m.name.to_vec(), m.thin)),
        })
        .collect();
    Ok(DynamicInputs { objects: selected.objects, dsos, owners })
}
