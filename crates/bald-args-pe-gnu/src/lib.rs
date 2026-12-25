pub mod last_wins;
pub mod switch;

use bald_args_pe::PeArgs;
use bald_driver_options::{Driver, ProgramDriver, scan};
use std::ffi::OsStr;

/// A single-dash PE spelling with a valued GNU short prefix has a joined
/// operand in ELF emulation. The shared --base-file extension accepts both
/// dash forms. GNU's own long names (e.g. out-implib) still take precedence.
pub fn elf_short_operand(arg: &str) -> bool {
    let Some(body) = arg.strip_prefix('-') else { return false };
    let [short, _, ..] = body.as_bytes() else { return false };
    if !bald_args_spelling::scan::gnu_short_takes_value(*short) {
        return false;
    }
    let name = body.split_once('=').unwrap_or((body, "")).0;
    name != "base-file"
        && bald_driver_options::scan::pe_arity(name).is_some()
        && !bald_args_spelling::known_gnu_long_option(arg)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Emulation {
    Other,
    /// PE without an identified GNU x86 option table.
    Pe,
    I386Pe,
    I386Pep,
}

impl Emulation {
    fn named(name: &str) -> Self {
        match name {
            "i386pe" => Self::I386Pe,
            "i386pep" => Self::I386Pep,
            _ if bald_driver_options::scan::pe_emulation(name) => Self::Pe,
            _ => Self::Other,
        }
    }

    fn is_pe(self) -> bool {
        self != Self::Other
    }

    /// Match the early scan’s PE decision while retaining the exact x86 table.
    fn overridden(self, origin: ProgramDriver, argv: &[&str]) -> Self {
        scan::selected_emulation(origin, argv, self.is_pe()).map_or(self, Self::named)
    }
}

/// The GNU PE option table selected by an x86 emulation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GnuPeTable {
    Unspecified,
    I386,
    Amd64,
}

/// When command scripts can see library directories named later in argv.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ScriptSearch {
    BeforeParsing,
    AtExplicitScript,
    ParsedDirectories,
}

impl ScriptSearch {
    /// Collect the lookahead on the first explicit command script, then reuse it.
    pub fn for_explicit_script(
        self,
        cache: &std::cell::OnceCell<Vec<std::path::PathBuf>>,
        collect: impl FnOnce() -> Vec<std::path::PathBuf>,
    ) -> &[std::path::PathBuf] {
        match self {
            Self::AtExplicitScript => cache.get_or_init(collect),
            Self::BeforeParsing | Self::ParsedDirectories => &[],
        }
    }
}

/// Native parser modes. Only GNU PE has an x86 option table. COFF and
/// Mach-O retain their own grammar when the invocation also selects PE emulation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParserDriver {
    Native,
    Gnu,
    Ld,
    GnuPe(GnuPeTable),
    Elf {
        bfd_semantics: bool,
    },
    /// `lld` is off for an `ld` that was given Mach-O options.
    Macho {
        pe_emulation: bool,
        lld: bool,
    },
    Coff {
        pe_emulation: bool,
    },
    Mingw,
}

impl ParserDriver {
    pub fn select(program: Option<&OsStr>, argv: &[&str], default_pe: bool, environment: Option<&str>) -> Self {
        let origin = ProgramDriver::for_program(program);
        let emulation = emulation(origin, program, argv, default_pe, environment);
        let driver = scan::selected_driver(origin, argv, emulation.is_pe());
        // A flavor-bearing alias can also end in -ld.bfd.
        let bfd = program.is_some_and(bald_args_spelling::names_ld_bfd);
        Self::of(driver, emulation, bfd, origin == ProgramDriver::Macho)
    }

    fn of(driver: Driver, emulation: Emulation, bfd_semantics: bool, lld: bool) -> Self {
        let pe_emulation = emulation.is_pe();
        match driver {
            Driver::Native => Self::Native,
            Driver::Gnu => Self::Gnu,
            Driver::Ld => Self::Ld,
            Driver::GnuPe => Self::GnuPe(match emulation {
                Emulation::I386Pe => GnuPeTable::I386,
                Emulation::I386Pep => GnuPeTable::Amd64,
                Emulation::Other | Emulation::Pe => GnuPeTable::Unspecified,
            }),
            Driver::Elf => Self::Elf { bfd_semantics },
            Driver::Macho => Self::Macho { pe_emulation, lld },
            Driver::Coff => Self::Coff { pe_emulation },
            Driver::Mingw => Self::Mingw,
        }
    }

    pub fn grammar(self) -> Driver {
        match self {
            Self::Native => Driver::Native,
            Self::Gnu => Driver::Gnu,
            Self::Ld => Driver::Ld,
            Self::GnuPe(_) => Driver::GnuPe,
            Self::Elf { .. } => Driver::Elf,
            Self::Macho { .. } => Driver::Macho,
            Self::Coff { .. } => Driver::Coff,
            Self::Mingw => Driver::Mingw,
        }
    }

    /// Prepare a validated word. The parser keeps the split head for
    /// diagnostics and renders a replacement only if one is needed.
    pub fn prepare_argument<'arg: 'text, 'text, I: Iterator<Item = &'arg str>>(
        self,
        argv: &mut bald_args_spelling::ArgumentCursor<'arg, I>,
        arg: &'text str,
        source: &'arg str,
        expanded: bool,
        short_joined: bool,
    ) -> (&'text str, Option<(&'static str, &'text str)>) {
        let head = self.split_argument(argv, arg, source, expanded, short_joined);
        (head, self.canonical_parts(head, short_joined))
    }

    /// Choose which spelling to split. An expanded argument borrows its
    /// value from the original word even if the expanded name is temporary.
    fn split_argument<'arg: 'text, 'text, I: Iterator<Item = &'arg str>>(
        self,
        argv: &mut bald_args_spelling::ArgumentCursor<'arg, I>,
        arg: &'text str,
        source: &'arg str,
        expanded: bool,
        short_joined: bool,
    ) -> &'text str {
        if arg == "-undefined" {
            match self {
                Self::Macho { .. } => return arg,
                Self::Gnu | Self::Ld | Self::GnuPe(_) => return "--undefined",
                Self::Native | Self::Elf { .. } | Self::Coff { .. } | Self::Mingw => {}
            }
        }
        if short_joined || !arg.starts_with('-') {
            return arg;
        }
        if expanded { argv.split_expanded(arg, source) } else { argv.split(source) }
    }

    /// Return the dash replacement only when the selected grammar permits
    /// the rewrite. A GNU short operand takes precedence over a PE alias.
    fn canonical_parts(self, arg: &str, short_joined: bool) -> Option<(&'static str, &str)> {
        if short_joined || matches!(self, Self::Macho { .. } | Self::Coff { .. }) {
            return None;
        }
        let parts = bald_args_spelling::canonical_parts(arg, self.elf_lld_syntax())?;
        if matches!(self, Self::Gnu | Self::Ld) && elf_short_operand(arg) {
            return None;
        }
        Some(parts)
    }

    pub fn is_pe(self) -> bool {
        matches!(
            self,
            Self::GnuPe(_) | Self::Mingw | Self::Coff { pe_emulation: true } | Self::Macho { pe_emulation: true, .. }
        )
    }

    pub fn script_directories(self, words: &[&str]) -> Vec<std::path::PathBuf> {
        let driver = self.grammar();
        // Only scan for the final --sysroot if a marked -L path needs it.
        let root = std::cell::LazyCell::new(|| {
            scan::Options::new(words, driver)
                .filter_map(|(arg, values)| match arg {
                    "--sysroot" => values.first().copied(),
                    _ => arg.strip_prefix("--sysroot="),
                })
                .last()
                .map(std::path::Path::new)
        });
        scan::lld_library_paths(words, driver)
            .map(|path| {
                let marked = self.lld_semantics() && path.starts_with('=');
                let expanded = if marked { bald_script_text::lld_directory(path.as_ref(), *root) } else { None };
                expanded.unwrap_or_else(|| path.into())
            })
            .collect()
    }

    /// A matching native BFD target needs no ELF output conversion.
    pub fn native_output(self, pe: &PeArgs, relocatable: bool, explicit: Option<&str>) -> bool {
        let Some(name) = explicit else { return false };
        let Some(i386) = self.gnu_pe_i386() else { return false };
        name == pe_output_format(pe.machine.unwrap_or(if i386 { 0x14c } else { 0x8664 }), relocatable)
    }

    pub fn script_search(self) -> ScriptSearch {
        match self {
            Self::Elf { .. } | Self::Mingw => ScriptSearch::BeforeParsing,
            Self::Native | Self::Ld => ScriptSearch::AtExplicitScript,
            Self::Gnu | Self::GnuPe(_) | Self::Macho { .. } | Self::Coff { .. } => ScriptSearch::ParsedDirectories,
        }
    }

    pub fn elf_lld_syntax(self) -> bool {
        matches!(self, Self::Elf { .. } | Self::Mingw)
    }

    pub fn lld_semantics(self) -> bool {
        matches!(self, Self::Native | Self::Ld | Self::Mingw | Self::Elf { bfd_semantics: false })
    }

    /// Whether the program itself is ld64.lld.
    pub fn lld_macho(self) -> bool {
        matches!(self, Self::Macho { lld: true, .. })
    }

    pub fn gnu_pe_i386(self) -> Option<bool> {
        match self {
            Self::GnuPe(GnuPeTable::I386) => Some(true),
            Self::GnuPe(GnuPeTable::Amd64) => Some(false),
            Self::Native
            | Self::Gnu
            | Self::Ld
            | Self::GnuPe(GnuPeTable::Unspecified)
            | Self::Elf { .. }
            | Self::Macho { .. }
            | Self::Coff { .. }
            | Self::Mingw => None,
        }
    }
}

/// Whether the command line selects a PE emulation before any option is
/// parsed: `-m i386pep`, `i386pe`, ld.lld's `arm64pe` or `arm64ecpe`, or a MinGW
/// linker's name (`x86_64-w64-mingw32-ld`), whose default it is. Unlike GNU
/// ld and ld.lld, which take a `-m` anywhere in argv, a `-m` word that is
/// another option's operand (`--soname -m`) selects nothing.
fn emulation(
    origin: ProgramDriver,
    program: Option<&std::ffi::OsStr>,
    argv: &[&str],
    default_pe: bool,
    environment: Option<&str>,
) -> Emulation {
    let configured = if let Some(name) = environment {
        Emulation::named(name.strip_prefix("gld").unwrap_or(name))
    } else {
        match bald_driver_options::scan::program_machine(program) {
            Some(0x14c) => Emulation::I386Pe,
            Some(0x8664) => Emulation::I386Pep,
            Some(_) => Emulation::Pe,
            None => Emulation::Other,
        }
    };
    let default = if default_pe && !configured.is_pe() { Emulation::Pe } else { configured };
    default.overridden(origin, argv)
}

/// `--name[=value]` for a one-dash `-name[=value]` naming one of the PE
/// emulation's long options. GNU ld reads options with getopt_long_only,
/// which tries a one-dash word as a long option before splitting it into
/// short ones: `-heap 0x200000` is `--heap`, not `-h eap`.
pub fn long_option(arg: &str) -> Option<String> {
    single_dash_pe(arg).then(|| format!("-{arg}"))
}

fn single_dash_pe(arg: &str) -> bool {
    let Some(rest) = arg.strip_prefix('-') else { return false };
    !rest.starts_with('-') && scan::pe_arity(bald_args_spelling::scan::before_equals(rest)).is_some()
}

/// Take one of GNU ld's PE image header switches. Each sets or clears its
/// DllCharacteristics bit, and some the base relocations, falling through
/// as `pep.em` does: `--high-entropy-va` implies `--dynamicbase`, which
/// implies `--enable-reloc-section`; `--disable-reloc-section` implies
/// `--disable-dynamicbase`, which implies `--disable-high-entropy-va`.
pub fn header_switch(arg: &str, pe: &mut PeArgs) -> bool {
    let relocations = |pe: &mut PeArgs| pe.fixed = false;
    match arg {
        "--high-entropy-va" => {
            pe.header.high_entropy_va = true;
            pe.dynamic_base = Some(true);
            relocations(pe);
        }
        "--dynamicbase" => {
            pe.dynamic_base = Some(true);
            relocations(pe);
        }
        "--enable-reloc-section" => relocations(pe),
        "--disable-reloc-section" => {
            pe.fixed = true;
            pe.dynamic_base = Some(false);
            pe.header.high_entropy_va = false;
        }
        "--disable-dynamicbase" | "--no-dynamicbase" => {
            pe.dynamic_base = Some(false);
            pe.header.high_entropy_va = false;
        }
        "--disable-high-entropy-va" | "--no-high-entropy-va" => pe.header.high_entropy_va = false,
        "--nxcompat" | "--disable-nxcompat" | "--no-nxcompat" => pe.header.nx_compat = arg == "--nxcompat",
        "--tsaware" | "--disable-tsaware" => {
            pe.terminal_server_aware = Some(arg == "--tsaware");
        }
        "--no-seh" | "--disable-no-seh" => pe.no_seh = arg == "--no-seh",
        "--no-isolation" | "--disable-no-isolation" => {
            pe.header.allow_isolation = arg != "--no-isolation";
        }
        "--no-bind" | "--disable-no-bind" => pe.header.allow_bind = arg != "--no-bind",
        "--wdmdriver" | "--disable-wdmdriver" => pe.driver_wdm = arg == "--wdmdriver",
        "--forceinteg" | "--disable-forceinteg" => pe.header.integrity_check = arg == "--forceinteg",
        "--no-insert-timestamp" => {
            pe.timestamp = 0;
            pe.timestamp_explicit = true;
        }
        "--no-default-excludes" => pe.no_default_excludes = true,
        // i386's start of the range, read as strtoul(VALUE, NULL, 0); pe.em
        // reads only a non-empty VALUE, so an empty one is the bare switch.
        _ if let Some(start) = arg.strip_prefix("--enable-auto-image-base=") => {
            pe.auto_image_base = true;
            if !start.is_empty() {
                pe.auto_image_base_start = Some(strtoul(start));
            }
        }
        // GNU ld's default; Bald's own writes zero, for reproducible links.
        "--insert-timestamp" => {
            pe.timestamp = now();
            pe.timestamp_explicit = true;
        }
        _ => return false,
    }
    true
}

/// LLD validates the epoch as a 32-bit unsigned integer.
pub fn source_date_epoch() -> Result<u32, String> {
    let Some(epoch) = bald_env::get(bald_env::Var::SourceDateEpoch) else { return Ok(0) };
    let epoch = epoch.to_string_lossy();
    bald_args_spelling::numbers::llvm_unsigned(&epoch, 0)
        .and_then(|value| u32::try_from(value).ok())
        .ok_or_else(|| format!("invalid SOURCE_DATE_EPOCH timestamp: {epoch}.  Expected 32-bit integer"))
}

/// The time to stamp: `SOURCE_DATE_EPOCH` as GNU ld 2.44's
/// `bfd_get_current_time` reads it (strtoull with base 0, so `0x10` is 16,
/// `010` is 8 and a non-numeric value is 0), else now.
fn now() -> u32 {
    match bald_env::get(bald_env::Var::SourceDateEpoch) {
        Some(epoch) => strtoul(&epoch.to_string_lossy()) as u32,
        None => {
            std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |since| since.as_secs()) as u32
        }
    }
}

/// C's `strtoul(text, NULL, 0)` for an address: `0x` hexadecimal, `0`
/// octal, else decimal, as far as the digits go; 0 without digits.
fn strtoul(text: &str) -> u64 {
    bald_args_spelling::numbers::strtoul(text).0.unwrap_or(0)
}

/// GNU's configured-output probe has BFD names for ELF and PE, not Mach-O.
#[cold]
pub fn output_format(
    program: Option<&OsStr>,
    pe: bool,
    macho: bool,
    machine: Option<u16>,
    relocatable: bool,
    explicit: Option<&str>,
) -> Result<Option<&'static str>, &'static str> {
    use bald_args_spelling::program::{Flavor, flavor, name};
    let frontend = name(program);
    if macho || frontend == Some("bald-macho") || flavor(program) == Some(Flavor::Macho) {
        return Err("--print-output-format is only available for ELF and PE/COFF targets");
    }
    if !pe && machine.is_none() && frontend != Some("bald-pe") && flavor(program) != Some(Flavor::Coff) {
        return Ok(None);
    }
    if explicit.is_some() {
        return Err("--oformat requires ELF inputs; this link selects PE/COFF");
    }
    Ok(Some(pe_output_format(machine.unwrap_or(0x8664), relocatable)))
}

pub fn pe_output_format(machine: u16, relocatable: bool) -> &'static str {
    match (machine, relocatable) {
        (0x14c, false) => "pei-i386",
        (0x14c, true) => "pe-i386",
        (0xaa64, false) => "pei-aarch64-little",
        (0xaa64, true) => "pe-aarch64-little",
        (_, false) => "pei-x86-64",
        (_, true) => "pe-x86-64",
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn negative_header_aliases_preserve_switch_order() {
        for name in ["dynamicbase", "nxcompat", "high-entropy-va"] {
            let mut alias = PeArgs::default();
            let mut disable = PeArgs::default();
            for pe in [&mut alias, &mut disable] {
                header_switch("--high-entropy-va", pe);
                header_switch("--nxcompat", pe);
            }
            assert!(header_switch(&format!("--no-{name}"), &mut alias));
            assert!(header_switch(&format!("--disable-{name}"), &mut disable));
            assert_eq!(
                (alias.dynamic_base, alias.header.high_entropy_va, alias.header.nx_compat, alias.fixed),
                (disable.dynamic_base, disable.header.high_entropy_va, disable.header.nx_compat, disable.fixed)
            );
        }
    }

    #[test]
    fn option_separator_prevents_file_names_from_selecting_an_emulation() {
        assert!(!ParserDriver::select(None, &["--", "-mi386pep"], false, None).is_pe());
        assert!(!ParserDriver::select(None, &["--", "-m", "i386pe"], false, None).is_pe());
        assert!(ParserDriver::select(None, &["-m", "i386pep", "--", "file.o"], false, None).is_pe());
        assert!(ParserDriver::select(Some("x86_64-w64-mingw32-ld".as_ref()), &["--", "a.o"], false, None).is_pe());
    }

    #[test]
    fn source_date_epoch_reads_as_strtoull_base_0() {
        let stamp = |text| strtoul(text) as u32;
        assert_eq!(stamp("1700000000"), 1_700_000_000);
        assert_eq!(stamp("  42abc"), 42);
        assert_eq!(stamp("0x10"), 16);
        assert_eq!(stamp("010"), 8);
        assert_eq!(stamp("abc"), 0);
        assert_eq!(stamp(""), 0);
        assert_eq!(stamp("-5"), 4_294_967_291);
        assert_eq!(stamp("99999999999"), 1_215_752_191);
        assert_eq!(stamp("99999999999999999999"), u32::MAX);
    }

    #[test]
    fn one_dash_long_options_are_long_in_a_pe_emulation() {
        assert_eq!(long_option("-heap").as_deref(), Some("--heap"));
        assert_eq!(long_option("-pdb=").as_deref(), Some("--pdb="));
        assert_eq!(long_option("-high-entropy-va").as_deref(), Some("--high-entropy-va"));
        assert_eq!(long_option("--heap"), None);
        assert_eq!(long_option("-hfoo"), None);
        assert_eq!(long_option("-o"), None);
        assert!(ParserDriver::select(None, &["-m", "i386pep", "a.o"], false, None).is_pe());
        assert!(ParserDriver::select(None, &["-mi386pe", "a.o"], false, None).is_pe());
        assert!(ParserDriver::select(Some("x86_64-w64-mingw32-ld".as_ref()), &["a.o"], false, None).is_pe());
        assert!(!ParserDriver::select(Some("ld".as_ref()), &["-m", "elf_x86_64", "-m"], false, None).is_pe());
    }

    #[test]
    fn header_switches_fall_through_as_gnu_ld_does() {
        let mut pe = PeArgs::default();
        assert!(header_switch("--disable-dynamicbase", &mut pe));
        assert_eq!((pe.dynamic_base, pe.header.high_entropy_va), (Some(false), false));
        assert!(!pe.fixed);
        header_switch("--high-entropy-va", &mut pe);
        assert_eq!((pe.dynamic_base, pe.header.high_entropy_va), (Some(true), true));
        header_switch("--disable-reloc-section", &mut pe);
        assert!(pe.fixed && pe.dynamic_base == Some(false) && !pe.header.high_entropy_va);
        header_switch("--dynamicbase", &mut pe);
        assert!(!pe.fixed && pe.dynamic_base == Some(true) && !pe.header.high_entropy_va);
        assert!(!header_switch("--heap", &mut pe));
    }

    #[test]
    fn auto_image_base_takes_a_start_and_default_excludes_can_go() {
        let mut pe = PeArgs::default();
        assert!(header_switch("--enable-auto-image-base=0x60000000", &mut pe));
        assert!(pe.auto_image_base && pe.auto_image_base_start == Some(0x6000_0000));
        assert!(header_switch("--enable-auto-image-base=", &mut pe));
        assert!(pe.auto_image_base && pe.auto_image_base_start == Some(0x6000_0000));
        let mut fresh = PeArgs::default();
        assert!(header_switch("--enable-auto-image-base=", &mut fresh));
        assert!(fresh.auto_image_base && fresh.auto_image_base_start.is_none());
        assert!(header_switch("--no-default-excludes", &mut pe));
        assert!(pe.no_default_excludes);
        assert_eq!(strtoul("010"), 8);
        assert_eq!(strtoul("123abc"), 123);
        assert_eq!(strtoul("zz"), 0);
    }
}

#[cfg(test)]
mod packed_tests {
    const LONG_OPTIONS: &[&str] = &[
        "add-stdcall-alias",
        "base-file",
        "build-id",
        "compat-implib",
        "disable-auto-image-base",
        "disable-auto-import",
        "disable-dynamicbase",
        "disable-forceinteg",
        "disable-high-entropy-va",
        "disable-long-section-names",
        "disable-no-bind",
        "disable-no-isolation",
        "disable-no-seh",
        "disable-nxcompat",
        "disable-reloc-section",
        "disable-runtime-pseudo-reloc",
        "disable-stdcall-fixup",
        "disable-tsaware",
        "disable-wdmdriver",
        "dll",
        "dll-search-prefix",
        "dynamicbase",
        "enable-auto-image-base",
        "enable-auto-import",
        "enable-extra-pep-debug",
        "enable-long-section-names",
        "enable-reloc-section",
        "enable-runtime-pseudo-reloc",
        "enable-runtime-pseudo-reloc-v1",
        "enable-runtime-pseudo-reloc-v2",
        "enable-stdcall-fixup",
        "exclude-all-symbols",
        "exclude-libs",
        "exclude-modules-for-implib",
        "exclude-symbols",
        "export-all-symbols",
        "file-alignment",
        "forceinteg",
        "heap",
        "high-entropy-va",
        "image-base",
        "insert-timestamp",
        "kill-at",
        "leading-underscore",
        "major-image-version",
        "major-os-version",
        "major-subsystem-version",
        "minor-image-version",
        "minor-os-version",
        "minor-subsystem-version",
        "no-bind",
        "no-default-excludes",
        "no-dynamicbase",
        "no-high-entropy-va",
        "no-insert-timestamp",
        "no-isolation",
        "no-leading-underscore",
        "no-nxcompat",
        "no-seh",
        "nxcompat",
        "out-implib",
        "output-def",
        "pdb",
        "section-alignment",
        "stack",
        "subsystem",
        "support-old-code",
        "tsaware",
        "use-nul-prefixed-import-tables",
        "warn-duplicate-exports",
        "wdmdriver",
    ];
    #[test]
    fn all_pe_prefixes_keep_the_original_ambiguity_and_identity_rules() {
        assert_eq!(bald_driver_options::scan::pe_long_options().collect::<Vec<_>>(), LONG_OPTIONS);
        for name in LONG_OPTIONS {
            for length in 2..=name.len() {
                for dash in ["-", "--"] {
                    for suffix in ["", "=value"] {
                        let arg = format!("{dash}{}{suffix}", &name[..length]);
                        assert_eq!(
                            bald_args_spelling::gnu_abbreviation_iter(
                                &arg,
                                bald_driver_options::scan::pe_long_options()
                            ),
                            bald_args_spelling::gnu_abbreviation_with(&arg, LONG_OPTIONS),
                            "{arg}"
                        );
                    }
                }
            }
        }
    }
}
