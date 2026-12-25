#![forbid(clippy::pub_use)]
use std::ffi::OsStr;
pub mod scan;
use bald_driver_options_trie::{Node, lookup};
include!(concat!(env!("OUT_DIR"), "/schema.rs"));
include!(concat!(env!("OUT_DIR"), "/macho_arity.rs"));
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Driver {
    Native,
    /// Explicit GNU BFD personality.
    Gnu,
    /// Conventional ld name: GNU spelling with LLD ELF semantics.
    Ld,
    GnuPe,
    Elf,
    Macho,
    Coff,
    Mingw,
}
/// Native grammar selected by the executable name, before any emulation or Darwin override.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProgramDriver {
    Native,
    Gnu,
    Ld,
    Elf,
    Macho,
    Coff,
}
impl ProgramDriver {
    pub fn for_program(program: Option<&OsStr>) -> Self {
        use bald_args_spelling::program::{Flavor, ends_with_ignore_case, flavor, name};
        match flavor(program) {
            Some(Flavor::Coff) => Self::Coff,
            Some(Flavor::Macho) => Self::Macho,
            Some(Flavor::Elf) => Self::Elf,
            _ => match name(program).unwrap_or("") {
                n if n.eq_ignore_ascii_case("ld.bfd") || ends_with_ignore_case(n, "-ld.bfd") => Self::Gnu,
                n if ["ld", "ld.gold"].iter().any(|exact| n.eq_ignore_ascii_case(exact))
                    || ["-ld", "ld.bfd"].iter().any(|suffix| ends_with_ignore_case(n, suffix)) =>
                {
                    Self::Ld
                }
                _ => Self::Native,
            },
        }
    }

    pub fn grammar(self, pe: bool) -> Driver {
        match self {
            Self::Elf if pe => Driver::Mingw,
            Self::Native | Self::Ld | Self::Gnu if pe => Driver::GnuPe,
            Self::Native => Driver::Native,
            Self::Ld => Driver::Ld,
            Self::Gnu => Driver::Gnu,
            Self::Elf => Driver::Elf,
            Self::Macho => Driver::Macho,
            Self::Coff => Driver::Coff,
        }
    }
}
impl Driver {
    pub fn llvm(self) -> bool {
        matches!(self, Self::Elf | Self::Macho | Self::Coff | Self::Mingw)
    }
    fn schema(self) -> &'static [Node] {
        match self {
            Self::Elf => ELF,
            Self::Macho => MACHO,
            Self::Coff => COFF,
            Self::Mingw => MINGW,
            Self::Native | Self::Ld | Self::Gnu | Self::GnuPe => &[],
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Matched {
    /// A short joined option must reach the short-option parser unchanged.
    pub short_joined: bool,
}
impl Matched {
    /// GNU PE gives -lNAME priority over long options. MinGW's LLVM table
    /// decides whether the word matched the short option or a longer spelling.
    pub fn pe_library(self, driver: Driver, word: &str) -> Option<&str> {
        let pe = driver == Driver::GnuPe || (driver == Driver::Mingw && self.short_joined);
        word.strip_prefix("-l").filter(|name| pe && !name.is_empty())
    }
}

fn matched(driver: Driver, arg: &str) -> Option<Matched> {
    let (accepted, short) = lookup(driver.schema(), arg, driver == Driver::Coff);
    (accepted != 0).then_some(Matched { short_joined: short != 0 })
}

/// Bald's own process, threading and retained-link controls are available
/// independently of the emulated driver's option vocabulary.
fn extension(driver: Driver, arg: &str) -> bool {
    let name = bald_args_spelling::scan::before_equals(arg);
    matches!(
        name,
        "--help-all"
            | "--help-hidden"
            | "--detach"
            | "-detach"
            | "--no-detach"
            | "-no-detach"
            | "--reproduce"
            | "--repro"
            | "-repro"
            | "--chroot"
            | "-chroot"
            | "--lto-adapter"
            | "--cache"
            | "--threads"
            | "--dependency-file"
            | "--no-fork"
            | "-no-fork"
            | "--fork"
            | "-fork"
            | "--stats"
            | "--time-trace"
            | "-stats"
            | "--perf"
            | "-perf"
            | "--quick-exit"
            | "-quick-exit"
            | "--no-quick-exit"
            | "-no-quick-exit"
            | "--no-threads"
            | "--incremental"
            | "--no-incremental"
            | "--incremental-full"
            | "--incremental-record"
            | "--lto-library"
            | "--lto-worker"
            | "--mmap-output-file"
            | "--no-mmap-output-file"
    ) || name.starts_with("--bald-")
        || driver == Driver::Coff
            && (matches!(name, "--verbose" | "--msvc-ltcg" | "--msvc-c2") || arg.starts_with("--lto-O") || link_exe_option(arg))
        // Documented native layout/report controls extend only the ELF driver.
        || driver == Driver::Elf
            && matches!(
                name,
                "--spare-program-headers"
                    | "--section-order"
                    | "--section-align"
                    | "--physical-image-base"
                    | "--filler"
                    | "--reverse-sections"
                    | "--separate-debug-file"
                    | "--zero-to-bss"
                    | "--discard-section"
                    | "--no-discard-section"
                    | "--relocatable-merge-sections"
                    | "--print-dependencies"
                    | "--print-symbol-counts"
                    // LLD before 23, and so Clang up to 22 and Android's NDK.
                    | "--android-memtag-mode"
                    | "--android-memtag-heap"
                    | "--no-android-memtag-heap"
                    | "--android-memtag-stack"
                    | "--no-android-memtag-stack"
            )
}

/// link.exe options lld-link lacks, which the PE parser ignores: `/CLR...` and
/// others, for CLR images only (LLD #35687), and `/WINMD:NO` (LLD #58445).
fn link_exe_option(arg: &str) -> bool {
    let [0..=127, ..] = arg.as_bytes() else { return false };
    let option = arg.split_at(1).1;
    let (name, value) = option.split_once(':').unwrap_or((option, ""));
    const CLR: &str = "clrthreadattribute clrimagetype clrsupportlasterror clrunmanagedcodecheck noassembly \
                       assemblyresource assemblylinkresource assemblymodule keyfile keycontainer";
    CLR.split(' ').any(|option| name.eq_ignore_ascii_case(option))
        || name.eq_ignore_ascii_case("winmd") && value.eq_ignore_ascii_case("no")
}

/// GNU ld's `-T FILE`, `-TFILE` and `--script[=]FILE` (not `-Ttext`, `-Tdata`
/// or `-Tbss`), which LLD's MinGW driver lacks (LLD #185312), for PE scripts.
fn mingw_script(driver: Driver, arg: &str) -> Option<Matched> {
    let separate = matches!(arg, "-T" | "--script" | "-script") || arg.starts_with("--script=");
    if driver != Driver::Mingw || separate || arg.starts_with("-script=") {
        return (driver == Driver::Mingw).then_some(Matched { short_joined: false });
    }
    let file = arg.strip_prefix("-T").filter(|file| !file.is_empty())?;
    let address = file.starts_with("text") || file.starts_with("data") || file.starts_with("bss");
    (!address).then_some(Matched { short_joined: true })
}

fn accepts_gnu(driver: Driver, arg: &str) -> bool {
    let Some(rest) = arg.strip_prefix('-') else { return false };
    let short = rest.as_bytes().first().copied();
    let single = rest.len() == 1;
    if !arg.starts_with("--")
        && short.is_some_and(move |c| {
            if single {
                b"aAbdcDeEfFgGhHiIlLmMnNoOpPqQrRsStTuUvVxXyYz".contains(&c)
            } else {
                b"aAbefFGhIlLmNoOpPRuUyYz".contains(&c)
            }
        })
    {
        return true;
    }
    // ELF, Mach-O and MinGW share one index for GNU's foreign-option check.
    let (accepted, _) = lookup(GNU, arg, false);
    if accepted & 1 != 0 || driver == Driver::GnuPe && accepted & 4 != 0 {
        return true;
    }
    // GNU parsing remains governed by its own long/short tables. Prevent
    // a foreign exact spelling from falling through to the Mach-O table.
    let foreign = accepted & 6 != 0 || matched(Driver::Coff, arg).is_some();
    // GNU reads `-wx` as the cluster -w -x, not lld-link's /WX.
    let cluster = rest.len() > 1 && rest.bytes().all(|c| b"dEgiMnNqrsStvVwxX()".contains(&c));
    !foreign
        || cluster
        || bald_args_spelling::known_gnu_long_option(arg)
        || bald_args_spelling::scan::gnu_expansion(arg).is_some()
}

/// `None` means a token is outside this driver's prefix/arity table.
pub fn validate(driver: Driver, arg: &str) -> Option<Matched> {
    if driver == Driver::Native || extension(driver, arg) {
        return Some(Matched { short_joined: false });
    }
    // GNU ld switches that GCC drivers pass and LLD lacks (LLD #155116,
    // #59071): the Cortex-A53 835769 fix, which Bald implements, and Arm's
    // build-attribute size warnings, which Bald does not emit.
    if driver == Driver::Elf
        && (arg.starts_with("--section-ordering-file=")
            || arg.starts_with("--demangle=")
            || matches!(
                arg,
                "--section-ordering-file"
                    | "--fix-cortex-a53-835769"
                    | "--no-fix-cortex-a53-835769"
                    | "--no-enum-size-warning"
                    | "--no-wchar-size-warning"
            ))
    {
        return Some(Matched { short_joined: false });
    }
    if let Some(matched) = mingw_script(driver, arg) {
        return Some(matched);
    }
    if matches!(driver, Driver::Ld | Driver::Gnu | Driver::GnuPe) {
        return accepts_gnu(driver, arg).then_some(Matched { short_joined: false });
    }
    matched(driver, arg).or_else(|| {
        if driver != Driver::Coff {
            return None;
        }
        let option = arg.strip_prefix(['/', '-'])?;
        let name = option.split_once(':').unwrap_or((option, "")).0;
        (name.eq_ignore_ascii_case("ifcmap") || name.eq_ignore_ascii_case("ifcdebugrecords"))
            .then_some(Matched { short_joined: false })
    })
}

/// Whether the native driver, which reads every format's options, takes one
/// that only another format's linker has: neither ld nor ld.lld does.
/// A build system asks whether a linker has an option by linking with it.
pub fn foreign_to_elf(driver: Driver, arg: &str) -> bool {
    // ld reads `-bind_at_load` as an input format it does not know.
    let misread = || arg.starts_with("-b") && matched(Driver::Macho, arg).is_some();
    driver == Driver::Native
        && validate(Driver::Elf, arg).is_none()
        && (validate(Driver::Ld, arg).is_none() || misread())
}

/// Case-insensitive COFF '?' prefixes name the same option as '-' or '/'.
#[cold]
pub fn normalize_coff(driver: Driver, arg: &str) -> Option<String> {
    coff_question(driver, arg).map(|rest| format!("/{rest}"))
}

fn coff_question(driver: Driver, arg: &str) -> Option<&str> {
    if !matches!(driver, Driver::Native | Driver::Coff) {
        return None;
    }
    let rest = arg.strip_prefix(['/', '-'])?.strip_prefix('?')?;
    // An unrecognized /?name can be a literal filename in automatic mode.
    if driver == Driver::Native && (rest.is_empty() || matched(Driver::Coff, arg).is_none()) {
        return None;
    }
    Some(rest)
}

/// An empty report name supplies no explicit destination.
pub fn report_path(value: &str) -> Option<std::path::PathBuf> {
    (!value.is_empty()).then(|| value.into())
}
