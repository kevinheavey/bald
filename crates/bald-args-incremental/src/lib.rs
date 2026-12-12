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
    /// Cargo is linking a test, bench or build script: `CARGO_CRATE_NAME`
    /// set without `CARGO_BIN_NAME`, or naming a build script (see
    /// [`cargo_test_or_script`]).
    pub cargo_test_or_script: bool,
    /// Whether the link's own objects carry debug information (see
    /// `bald_debug_probe::sample`), asked only when nothing else decides.
    /// Parsing without one reads no input.
    pub debug_info: Option<DebugProbe>,
}

/// A native link's [`Hints`]: `BALD_INCREMENTAL`, the test switch, a GCC
/// driver's `-O`, and Cargo's target variables.
pub fn hints() -> Hints {
    let options = bald_env::get(bald_env::Var::CollectGccOptions);
    let compiler_optimized = (options.as_deref().and_then(std::ffi::OsStr::to_str))
        .and_then(bald_gcc_options::split)
        .is_some_and(|options| bald_gcc_options::optimized(&options));
    Hints {
        requested: bald_env::incremental(),
        allowed: bald_env::default_incremental(),
        compiler_optimized,
        cargo_test_or_script: cargo_test_or_script(
            bald_env::get(bald_env::Var::CargoCrateName).as_deref(),
            bald_env::get(bald_env::Var::CargoBinName).is_some(),
        ),
        debug_info: Some(|paths| bald_debug_probe::sample(paths.iter().copied())),
    }
}

/// Whether Cargo is linking a test, bench or build script, from its
/// `CARGO_CRATE_NAME` and whether it set `CARGO_BIN_NAME`. Cargo sets the
/// crate name for every target, and the binary name only for binaries and
/// examples (a binary's own unit tests included, which this leaves out).
pub fn cargo_test_or_script(crate_name: Option<&std::ffi::OsStr>, bin_name: bool) -> bool {
    crate_name.is_some_and(|name| !bin_name || name.as_encoded_bytes().starts_with(b"build_script_"))
}

impl Default for Hints {
    fn default() -> Self {
        Self {
            requested: None,
            allowed: true,
            compiler_optimized: false,
            cargo_test_or_script: false,
            debug_info: None,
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
/// there are none to read. Without `allowed`, the default is off everywhere.
///
/// A Mach-O executable that Cargo links as a test, bench or build script
/// keeps the relink cache but not the layout. Cargo rebuilds such outputs
/// mostly when a dependency changes, and on macOS (a 10-core M4 rebuilding
/// 351 test binaries after an edit to a shared crate) the layout made the
/// build 21% slower: its larger images, state and background writes cost
/// more than its patches saved over the cache's plain patches and full links.
pub fn finish(state: &mut ParseState<'_>, hints: Hints) {
    let Hints { requested: _, allowed, compiler_optimized, cargo_test_or_script, debug_info } = hints;
    if state.elf_link.incremental_explicit {
        return;
    }
    if allowed && state.pe.lld_link {
        if !cargo_test_or_script && rustc_dev_pe(state) && bald_env::get(bald_env::Var::CargoBinName).is_some() {
            state.elf_link.incremental = true;
        }
        return;
    }
    state.elf_link.incremental = allowed
        && !(compiler_optimized
            || state.common.mode.relocatable()
            || state.common.strip_all
            || state.common.icf.mode() != IcfArg::None
            || state.macho.optimize > 0
            || lto_optimized(state)
            || state.script.explicit_script
            || !state.elf_layout.section_start.is_empty()
            || cargo_test_or_script && state.macho.ld64_syntax && !state.common.mode.shared());
    if state.elf_link.incremental
        && state.common.chroot.is_none()
        && let Some(probe) = debug_info
    {
        let paths: Vec<_> = (state.input.inputs.iter())
            .filter(|input| input.direct)
            .filter_map(|input| input.kind.file_path().map(std::path::Path::new))
            .collect();
        state.elf_link.incremental = probe(&paths) != Some(false);
    }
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
        && state.elf_layout.gc_sections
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
    last(&state.elf_link.plugin_opts).or_else(|| last(&state.common.llvm_options)).unwrap_or(false)
}
