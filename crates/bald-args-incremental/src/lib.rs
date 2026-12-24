//! Whether a link takes the incremental layout when its command line does
//! not say.

use bald_args_common::IcfArg;
use bald_args_state::ParseState;

/// Whether objects at these paths carry debug information; `None` when
/// none could be read.
pub type DebugProbe = fn(&[&std::path::Path]) -> Option<bool>;

/// What a link knows besides its command line.
#[derive(Clone, Copy, Debug)]
pub struct Hints {
    /// `BALD_INCREMENTAL`: the layout on or off as if the command line had
    /// said so, where it does not (see `bald_env::incremental`).
    pub requested: Option<bool>,
    /// Whether the layout may be the default at all (see
    /// `bald_env::default_incremental`).
    pub allowed: bool,
    /// The compiler driver that runs the link optimizes: GCC's `-O2` in
    /// `COLLECT_GCC_OPTIONS`, which reaches the linker as no option.
    pub compiler_optimized: bool,
    /// That driver was also asked for LTO, whose level reaches only
    /// `lto-wrapper`.
    pub compiler_lto: bool,
    /// Whether the output is an ELF file.
    pub elf: bool,
    pub cargo_target: CargoTarget,
    /// Whether the link's own objects carry debug information (see
    /// `bald_debug_probe::sample`), asked only when nothing else decides.
    /// Parsing without one reads no input.
    pub debug_info: Option<DebugProbe>,
    /// Whether they hold GCC's LTO code (`bald_debug_probe::sample_gcc_lto`),
    /// asked of an optimized link with debug information.
    pub gcc_lto: Option<DebugProbe>,
}

/// A native link's [`Hints`]: `BALD_INCREMENTAL`, the test switch, a GCC
/// driver's `-O` and `-flto`, and Cargo's target variables.
pub fn hints() -> Hints {
    let options = bald_env::get(bald_env::Var::CollectGccOptions);
    let options = options.as_deref().and_then(std::ffi::OsStr::to_str).and_then(bald_gcc_options::split);
    let options = options.unwrap_or_default();
    Hints {
        requested: bald_env::incremental(),
        allowed: bald_env::default_incremental(),
        compiler_optimized: bald_gcc_options::optimized(&options),
        compiler_lto: bald_gcc_options::lto(&options),
        elf: true,
        cargo_target: CargoTarget::classify(
            bald_env::get(bald_env::Var::CargoCrateName).as_deref(),
            bald_env::get(bald_env::Var::CargoBinName).is_some(),
        ),
        debug_info: Some(|paths| bald_debug_probe::sample(paths.iter().copied())),
        gcc_lto: Some(|paths| bald_debug_probe::sample_gcc_lto(paths.iter().copied())),
    }
}

/// Cargo sets the crate name for all targets and the binary name for
/// binaries and examples. A build script takes precedence over either.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CargoTarget {
    Binary,
    TestOrScript,
    Other,
}

impl CargoTarget {
    pub fn classify(crate_name: Option<&std::ffi::OsStr>, bin_name: bool) -> Self {
        match crate_name {
            Some(name) if !bin_name || name.as_encoded_bytes().starts_with(b"build_script_") => Self::TestOrScript,
            _ if bin_name => Self::Binary,
            _ => Self::Other,
        }
    }
}

impl Default for Hints {
    fn default() -> Self {
        Self {
            requested: None,
            allowed: true,
            compiler_optimized: false,
            compiler_lto: false,
            elf: true,
            cargo_target: CargoTarget::Other,
            debug_info: None,
            gcc_lto: None,
        }
    }
}

/// The incremental layout unless the command line asked for it or against
/// it: on, except for links that look like release builds or place sections
/// themselves. Release builds want the smallest output, which the layout's
/// slack and kept sections work against: `-O1` and above is what rustc passes
/// for them; `--gc-sections` is not, since rustc passes it to every build.
/// clang passes nothing like it for C and C++, except an LTO level for LTO
/// links (`-plugin-opt=O<n>`, `--lto-O<n>`): level 1 and above count too. A
/// `-T` script or a section address fixes where sections go, and the slack
/// would push them into each other or out of their memory regions. lld-link
/// command lines decide it in the PE driver. Otherwise, with nothing on the
/// command line to go by (clang passes C and C++ links no `-O`), the link's
/// own objects decide: on with debug information, off without; on when
/// there are none to read.
///
/// GCC's `-O` in `COLLECT_GCC_OPTIONS` counts as a release build's unless the
/// objects have debug information, as in CMake's RelWithDebInfo and the
/// default flags of Autotools. Those builds are edited too, and an output's
/// first link leaves no room (`bald_relink_strategy`), so one that is linked
/// once is as small as before. Hence it still counts where first links leave
/// room (Mach-O, hosts other than Unix), for PE, with the cache turned off,
/// where nothing uses the room, and with LTO. Without `allowed`, the default is off everywhere.
///
/// A Mach-O executable that Cargo links as a test, bench or build script
/// keeps the relink cache but not the layout. Cargo rebuilds such outputs
/// mostly when a dependency changes, and on macOS (a 10-core M4 rebuilding
/// 351 test binaries after an edit to a shared crate) the layout made the
/// build 21% slower: its larger images, state and background writes cost
/// more than its patches saved over the cache's plain patches and full links.
pub fn finish(state: &mut ParseState<'_>, hints: Hints) {
    let Hints { requested: _, allowed, compiler_optimized, compiler_lto, elf, cargo_target, debug_info, gcc_lto } =
        hints;
    if state.elf_link.args.incremental_requested {
        return;
    }
    if allowed && state.pe.lld_link {
        if cargo_target == CargoTarget::Binary && rustc_dev_pe(state) {
            state.elf_link.args.incremental = true;
        }
        return;
    }
    state.elf_link.args.incremental = allowed
        && !(compiler_optimized && (compiler_lto || !elf || !defers_and_caches(state))
            || state.common.mode.relocatable()
            || state.common.args.strip_all
            || state.common.icf.mode() != IcfArg::None
            || state.macho.optimize > 0
            || lto_optimized(state)
            || state.script.explicit_script
            || !state.elf_layout.args.section_start.is_empty()
            || cargo_target == CargoTarget::TestOrScript && state.macho.ld64_syntax && !state.common.mode.shared());
    if state.elf_link.args.incremental
        && let Some(probe) = debug_info
    {
        // Objects named in a `-filelist` (as Xcode and SwiftPM pass every
        // object) are the link's own as much as operands are.
        let listed = &state.macho.filelist_inputs;
        let paths: Vec<_> = (state.input.inputs.iter().enumerate())
            .filter(|&(index, input)| input.direct || listed.iter().any(|range| range.contains(&index)))
            .map(|(_, input)| input)
            .filter_map(|input| input.kind.file_path().map(std::path::Path::new))
            .collect();
        // Under `--chroot` (a `--repro` replay) the inputs are read where
        // the link reads them, so a replay lays out as the original did.
        let ask = |probe: DebugProbe| match state.common.args.chroot.as_deref() {
            Some(root) => probe_under(root, &paths, probe),
            None => probe(&paths),
        };
        let debug = ask(probe);
        let incremental = if compiler_optimized {
            debug == Some(true) && gcc_lto.and_then(ask) != Some(true)
        } else {
            debug != Some(false)
        };
        state.elf_link.args.incremental = incremental;
    }
}

/// Whether the first link of an output leaves no room for patches, and a
/// later one has a cache to use it with. Asked only for a GCC driver's link.
#[cold]
fn defers_and_caches(state: &ParseState<'_>) -> bool {
    cfg!(unix) && !matches!(bald_env::cache(state.common.args.cache.as_deref(), false), bald_env::CacheMode::Disabled)
}

/// Probe `paths` as a link under `--chroot root` opens them. Out of line,
/// so the probe of every other link stays as small as it was.
#[cold]
#[inline(never)]
fn probe_under(root: &std::path::Path, paths: &[&std::path::Path], probe: DebugProbe) -> Option<bool> {
    let rooted: Vec<_> = paths.iter().map(|path| bald_chroot::resolve(Some(root), path)).collect();
    probe(&rooted.iter().map(AsRef::as_ref).collect::<Vec<_>>())
}

/// An lld-link command line as rustc writes it for a debug build: `/DEBUG`
/// with `/OPT:REF,NOICF`, which rustc passes to every link unless asked
/// for `-C link-dead-code`. As in `link.exe`, the explicit REF turns the
/// incremental layout off (`bald_args_pe_options::slash::finish`), so every
/// edit of a Cargo binary linked in full on Windows: ruff's dev build 2.5 s
/// an edit, 1.3 s patched. For a Cargo binary (not a test, bench or build
/// script, as for Mach-O above) the layout stays on, keeping unreferenced
/// sections as it does for rustc's `--gc-sections` on ELF. Release builds
/// (`/OPT:REF,ICF`), `/ORDER`, `/PROFILE` and an explicit `/INCREMENTAL:NO`
/// still link without it.
fn rustc_dev_pe(state: &ParseState<'_>) -> bool {
    state.pe.debug_keep_sections
        && state.elf_layout.args.gc_sections
        && state.common.icf.mode() == IcfArg::None
        && !state.pe.profile
        && state.pe.order.is_empty()
        && !state.common.mode.relocatable()
}

/// An LLVM LTO level of 1 or above: the last `O<n>` plugin option (which
/// `--lto-O<n>` adds too), or ld64's `--lto-O<n>`.
fn lto_optimized(state: &ParseState<'_>) -> bool {
    let level = |option: &str| match option {
        "O0" | "-O0" => Some(false),
        "O1" | "O2" | "O3" | "-O1" | "-O2" | "-O3" => Some(true),
        _ => None,
    };
    let last = |options: &[String]| options.iter().rev().find_map(|option| level(option));
    last(&state.elf_link.args.plugin_opts).or_else(|| last(&state.common.args.llvm_options)).unwrap_or(false)
}
