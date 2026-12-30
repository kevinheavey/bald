use crate::lld::{self, Pending};
use crate::pe;
use anyhow::Result;
use bald_args_common::{Input, InputKind};
use bald_args_diagnostics::Diagnostics;
use bald_args_state::ParseState;
use bald_error::implementation::{literal, message as msg};
use std::path::{Path, PathBuf};
/// What the slash options have seen so far.
#[derive(Default)]
pub struct Flags {
    program: pe::Syntax,
    native_subsystem: bool,
    explicit_os_version: bool,
    explicit_ref: bool,
    explicit_icf: bool,
    pub explicit_debug: bool,
    /// A GNU option: the command line comes from a GNU-style (MinGW) driver.
    gnu: bool,
    pending: Pending,
}
impl Flags {
    #[inline]
    pub fn coff_options_only(&self, state: &ParseState<'_>) -> bool {
        state.pe.lld_link && !self.gnu
    }

    /// Decide executable-name defaults from the original, already-loaded argv[0].
    pub fn for_program(program: Option<&std::ffi::OsStr>) -> Self {
        let program = if bald_args_spelling::program::flavor(program) != Some(bald_args_spelling::program::Flavor::Coff)
        {
            pe::Syntax::Native
        } else if bald_args_spelling::program::name(program).is_some_and(|name| name.eq_ignore_ascii_case("link")) {
            pe::Syntax::MsLink
        } else {
            pe::Syntax::LldLink
        };
        Self { program, ..Self::default() }
    }
    /// Note the GNU spellings that also decide lld-link's late defaults.
    pub fn gnu_option(&mut self, arg: &str) {
        // Bald's own process and LTO controls say nothing about the driver.
        // Once a GNU option has been seen, later options cannot undo that choice.
        self.gnu = self.gnu
            || !matches!(
                arg.split('=').next().unwrap_or(arg).trim_start_matches('-'),
                "fork"
                    | "no-fork"
                    | "stats"
                    | "perf"
                    | "threads"
                    | "no-threads"
                    | "cache"
                    | "quick-exit"
                    | "no-quick-exit"
                    | "detach"
                    | "no-detach"
                    | "incremental"
                    | "no-incremental"
                    | "repro"
                    | "reproduce"
                    | "chroot"
                    | "dependency-file"
                    | "time-trace"
                    | "time-trace-file"
                    | "time-trace-granularity"
                    | "lto-library"
                    | "lto-adapter"
                    | "mmap-output-file"
                    | "no-mmap-output-file"
            );
        if let Some(version) = arg.strip_prefix("--major-").or_else(|| arg.strip_prefix("--minor-")) {
            self.explicit_os_version |= matches!(version.split('=').next(), Some("os-version" | "subsystem-version"));
        }
        self.explicit_ref |= matches!(arg, "--gc-sections" | "--no-gc-sections");
        self.explicit_icf |= arg.starts_with("--icf");
    }
}
/// Take an lld-link option. A recognised `/option` marks the command line
/// as an lld-link invocation.
pub fn handle(arg: &str, state: &mut ParseState<'_>, diagnostics: &Diagnostics, flags: &mut Flags) -> Result<bool> {
    // Ordinary input paths bypass option dispatch.
    if !arg.starts_with(['/', '-']) {
        return Ok(false);
    }
    // Apply COFF precedence here so --Xlink and direct arguments cannot diverge.
    let result = dispatch(arg, state, diagnostics, flags);
    if flags.program != pe::Syntax::Native || state.pe.lld_mingw || state.common.mode.lld() && arg.starts_with('/') {
        return state.last_wins.coff(arg, result);
    }
    result
}
fn dispatch(arg: &str, state: &mut ParseState<'_>, diagnostics: &Diagnostics, flags: &mut Flags) -> Result<bool> {
    let syntax = if state.pe.lld_link && state.pe.lld_mingw { pe::Syntax::LldLink } else { flags.program };
    let lld_link = syntax != pe::Syntax::Native;
    if lld_link && arg.eq_ignore_ascii_case("-add-stdcall-alias") {
        diagnostics.warn(format_args!("ignoring unknown argument '{arg}'"));
        return Ok(true);
    }
    let taken = if pe::handle(arg, state, diagnostics, syntax)? {
        let key = arg[1..].split(':').next().unwrap_or("");
        flags.explicit_debug |= key.eq_ignore_ascii_case("debug");
        flags.native_subsystem |= key.eq_ignore_ascii_case("subsystem");
        flags.explicit_os_version |= key.eq_ignore_ascii_case("osversion");
        true
    } else {
        lld::handle(arg, state, diagnostics, &mut flags.pending, lld_link)?
            || other(arg, state, flags)?
            || bald_args_pe_mingw::handle(arg, state, flags.program != pe::Syntax::Native)?
    };
    if taken && arg.starts_with('/') {
        state.pe.lld_link = true;
    }
    Ok(taken)
}
fn other(arg: &str, state: &mut ParseState<'_>, flags: &mut Flags) -> Result<bool> {
    let Some((key, value)) = arg[1..].split_once(':') else { return Ok(false) };
    if key.eq_ignore_ascii_case("opt") {
        let named = bald_args_pe_compat::opt(value, state)?;
        flags.explicit_ref |= named.reference;
        flags.explicit_icf |= named.icf;
        return Ok(true);
    }
    // Keep slash-form recognition narrow so ordinary absolute Unix paths
    // such as `/tmp/input.obj` remain input filenames.
    if key.eq_ignore_ascii_case("export") {
        if value.is_empty() || value.starts_with('\0') {
            return Err(literal("/EXPORT: requires an export specification"));
        }
        state.pe.exports.push(value.to_string());
        return Ok(true);
    }
    if key.eq_ignore_ascii_case("def") {
        if value.is_empty() {
            return Err(literal("/DEF: requires a module-definition path"));
        }
        // A later /DEF replaces the earlier file rather than merging fields.
        if !state.pe.definitions.is_empty() {
            state.input.inputs.retain(|input| !matches!(&input.kind,
                InputKind::File(path) if !input.direct && state.pe.definitions.iter().any(|old| old == std::path::Path::new(path.as_ref()))));
            state.pe.definitions.clear();
        }
        state.pe.definitions.push(PathBuf::from(value));
        state.input.inputs.push(Input {
            kind: InputKind::File(value.to_owned().into()),
            direct: false,
            script_applied: false,
            as_needed: state.input.as_needed,
            copy_needed: false,
            weak: false,
            whole_archive: state.input.whole_archive,
            link_static: state.input.link_static,
            binary: state.input.binary_format,
            lazy: state.input.groups.lazy(),
            group: 0,
        });
        return Ok(true);
    }
    Ok(false)
}
/// A slash before the first colon rules out a PE option name.
/// Slashes in option values, such as `/out:/tmp/app.exe`, do not.
pub fn is_nested_absolute_path(arg: &str) -> bool {
    arg.strip_prefix('/').is_some_and(|rest| rest.split_once(':').unwrap_or((rest, "")).0.contains('/'))
}

/// After a failed grammar lookup, use the original prefix. An unmatched
/// slash word can name an existing input. Resolve only the probe so the
/// actual input and diagnostics keep the original spelling.
#[cold]
pub fn unmatched_input(word: &str, diagnostics: &Diagnostics, root: Option<&Path>) -> Result<bool> {
    if word == "-" || word.starts_with('/') && bald_chroot::resolve(root, Path::new(word)).is_file() {
        return Ok(true);
    }
    if word.starts_with('/') {
        anyhow::bail!("unknown option {}", word.split(':').next().unwrap_or(word));
    }
    diagnostics.warn(format_args!("ignoring unknown argument '{word}'"));
    Ok(false)
}

/// Refuse a `/name` or `/name:value` that is no lld-link option and names
/// no file: lld-link would report it as a missing input, which hides the
/// typo. Absolute paths that exist stay inputs.
pub fn check_input(arg: &str) -> Result<()> {
    check_input_in(arg, None)
}

/// Apply the same switch check in a link with an optional `--chroot`.
pub fn check_input_in(arg: &str, root: Option<&Path>) -> Result<()> {
    let Some(rest) = arg.strip_prefix('/') else {
        return Ok(());
    };
    let name = rest.split_once(':').map_or(rest, |(name, _)| name);
    let option_like =
        !name.is_empty() && name.bytes().all(|byte| byte.is_ascii_alphanumeric() || byte == b'-' || byte == b'_');
    if option_like && !bald_chroot::resolve(root, Path::new(arg)).exists() {
        return Err(msg(format!("unknown option /{name}")));
    }
    Ok(())
}
fn side_output(output: &std::path::Path, coff: bool, extension: &str) -> PathBuf {
    if coff { bald_args_pe::coff_output_with_extension(output, extension) } else { output.with_extension(extension) }
}
/// The settings that depend on the whole command line.
///
/// An explicit COFF program or a command with slash options alone gets
/// lld-link defaults. Mixed GNU and slash options keep GNU defaults.
pub fn finish(state: &mut ParseState<'_>, flags: Flags) -> Result<()> {
    state.pe.lld_link = flags.program != pe::Syntax::Native || flags.coff_options_only(state);
    state.pe.native_msvc = state.pe.lld_link && flags.program != pe::Syntax::LldLink && !state.pe.lld_mingw;
    state.pe.entry = state.pe_entry.resolve(state.pe.native_msvc);
    if state.pe.lld_link {
        bald_args_pe_defaults::apply(state);
    }
    // LLD's MinGW driver takes the option through --Xlink.
    if (state.pe.lld_link || state.common.mode.lld())
        && !state.pe.manifest_explicit
        && !state.pe.manifest_dependencies.is_empty()
    {
        state.pe.manifest_side_by_side = true;
    }
    if (flags.native_subsystem || (state.common.mode.lld() && state.pe.subsystem.is_some()))
        && !flags.explicit_os_version
    {
        state.pe.header.os_version = state.pe.header.subsystem_version;
    }
    if state.pe.fixed && state.pe.dynamic_base == Some(true) {
        return Err(bald_args_pe_conflicts::Conflict::Relocation.error(state));
    }
    if state.pe.no_implib {
        state.pe.out_implib = None;
    }
    // lld-link writes a PDB for /DEBUG[:FULL|GHASH|NOGHASH] only, and
    // ignores /PDB otherwise; an empty /PDB: is the default name.
    let unnamed = (state.pe.pdb.as_ref()).is_some_and(|pdb| pdb.as_os_str().is_empty());
    if state.pe.lld_link && !state.pe.debug {
        state.pe.pdb = None;
    } else if unnamed && !state.pe.lld_link && !state.common.mode.lld() {
        // GNU ld's `--pdb=`: the output's base name, in the working
        // directory.
        let mut name = state.common.args.output.file_stem().unwrap_or_default().to_owned();
        name.push(".pdb");
        state.pe.pdb = Some(name.into());
    } else if state.pe.debug && state.pe.pdb.is_none() || unnamed {
        state.pe.pdb = Some(side_output(&state.common.args.output, state.pe.lld_link, "pdb"));
    }
    if state.pe.pdb.is_none() {
        state.pe.pdb_stripped = None;
        // lld-link reads /pdbpagesize only when it writes a PDB.
        if flags.program == pe::Syntax::LldLink || state.pe.lld_mingw {
            state.last_wins.without_pdb();
        }
    }
    if state.pe.map.is_none() {
        state.last_wins.without_map();
    }
    if let Some(file) = state.common.orders.coff.take(state.optimization.args.call_graph_profile_sort) {
        use bald_args_state::ordering::OrderFile;
        // Validate the active operands before opening either file.
        state.pe_size_errors.finish()?;
        state.last_wins.finish()?;
        match file {
            OrderFile::Conflict => return Err(bald_args_pe_conflicts::Conflict::Ordering.error(state)),
            OrderFile::Symbols(path) => lld::read_order(&path, state)?,
            OrderFile::CallGraph(path) => {
                bald_args_parse_c::optimization::call_graph_file(&path, &mut state.common, &mut state.optimization)?
            }
        }
    }
    if state.pe.lld_link && !state.elf_link.args.incremental_requested {
        // link.exe: /INCREMENTAL with /DEBUG, unless /OPT:REF or /OPT:ICF
        // was asked for, or /PROFILE or /ORDER given (quietly, as lld-link).
        // /OPT:REF,NOICF keeps it, and removes unused code as well.
        let asked_ref = bald_args_pe_compat::ref_forbids_patches(state, flags.explicit_ref, flags.explicit_icf);
        let asked_icf = flags.explicit_icf && state.common.icf.mode() != bald_args_common::IcfArg::None;
        state.elf_link.args.incremental =
            state.pe.debug_keep_sections && !asked_ref && !asked_icf && !state.pe.profile && state.pe.order.is_empty();
    }
    let incremental_ref = flags.program != pe::Syntax::LldLink
        && bald_args_pe_compat::incremental_ref_warning(state, flags.explicit_ref, flags.explicit_icf);
    state.pe.note_incremental_ref(incremental_ref);
    if incremental_ref {
        state.elf_link.args.incremental = false;
    }
    if flags.program == pe::Syntax::LldLink {
        bald_args_pe_compat::lld_incremental_override(state, flags.explicit_ref, flags.explicit_icf);
    }
    bald_args_pe_defaults::optimization(state, flags.explicit_ref, flags.explicit_icf);
    if !state.pe.order.is_empty() {
        if !state.optimization.args.call_graph_order.is_empty() {
            return Err(bald_args_pe_conflicts::Conflict::Ordering.error(state));
        }
        state.optimization.args.call_graph_profile_sort = bald_call_graph_types::CallGraphProfileSort::None;
    }
    // lld-link: a map without a file name goes beside the output, as `.map`.
    for map in [&mut state.pe.lld_map, &mut state.pe.map].into_iter().flatten() {
        if map.as_os_str().is_empty() {
            *map = side_output(&state.common.args.output, state.pe.lld_link, "map");
        }
    }
    let pending = flags.pending;
    if !pending.reproduce
        && let Some(dir) = &pending.link_repro
    {
        if !dir.as_os_str().is_empty() && !dir.is_dir() {
            return Err(msg(format!("/linkrepro: {} is not a directory", dir.display())));
        }
        state.common.args.reproduce = Some(dir.join("repro.tar"));
    }
    crate::sysroot::add_search_paths(&pending, state);
    Ok(())
}
pub fn is_help(arg: &str) -> bool {
    // lld-link's help_q: /??, -??, /? and -?.
    matches!(arg, "/?" | "-?" | "/??" | "-??")
        || arg.eq_ignore_ascii_case("/help")
        || arg.eq_ignore_ascii_case("-help")
        || arg.eq_ignore_ascii_case("--help")
}
