//! Identify options without interpreting their operands as new switches.
use crate::{Driver, GNU, ProgramDriver};
use bald_args_spelling::scan::{CommonOperand, joined_emulation};
use bald_driver_option_bounds::{may_be_owned, value_range};
use bald_driver_options_trie::{exact, table_max};
use std::ffi::OsStr;

fn native_exact<const COFF_FLAGS: bool>(arg: &str) -> Option<(usize, u8)> {
    exact(GNU, arg.bytes(), false).or_else(|| {
        if COFF_FLAGS && super::matched(Driver::Coff, arg).is_some() {
            return Some((0, 0));
        }
        bald_args_spelling::scan::parsed_long_alias(arg)
            .then(|| exact(GNU, std::iter::once(b'-').chain(arg.bytes()), false))
            .flatten()
    })
}

#[cold]
fn native_operand(driver: Driver, arg: &str) -> bool {
    let name = arg.strip_prefix("--").unwrap_or(&arg[1..]);
    let Ok(at) = crate::NATIVE.binary_search_by(|&(start, len, _)| {
        crate::NATIVE_NAMES[usize::from(start)..usize::from(start) + usize::from(len)].cmp(name)
    }) else {
        return false;
    };
    arg.starts_with("--")
        || (crate::NATIVE[at].2 || bald_args_spelling::scan::parsed_long_alias(arg))
            && (driver != Driver::Native || super::matched(Driver::Coff, arg).is_none())
}

fn pe_name((start, len, _): (u16, u8, bool)) -> &'static str {
    &crate::PE_NAMES[usize::from(start)..usize::from(start) + usize::from(len)]
}

pub fn pe_long_options() -> impl Iterator<Item = &'static str> + Clone {
    crate::PE_OPTIONS.iter().copied().map(pe_name)
}

fn pe_search(name: &str) -> Result<usize, usize> {
    crate::PE_OPTIONS.binary_search_by(|&entry| pe_name(entry).cmp(name))
}

pub fn pe_arity(name: &str) -> Option<usize> {
    let i = pe_search(name).ok()?;
    Some(usize::from(crate::PE_OPTIONS[i].2))
}

/// Separate words owned by this head before truncation at EOF.
pub fn operand_count(driver: Driver, arg: &str, next: Option<&str>) -> usize {
    if !arg.starts_with('-') || arg.contains('=') {
        return 0;
    }
    // All non-COFF grammars join -Ldir and take -o FILE. Darwin treats bare -m as a flag.
    if driver != Driver::Coff {
        match arg {
            "-L" | "-o" => return 1,
            "--export" if driver == Driver::Gnu => return 0,
            "-m" => return usize::from(driver != Driver::Macho),
            joined if joined.starts_with("-L") => return 0,
            joined if driver == Driver::Gnu && joined_emulation(joined).is_some() => return 0,
            _ => {}
        }
    }
    // GNU rewrites -lNAME as a library input before long-option lookup.
    if matches!(driver, Driver::Ld | Driver::Gnu | Driver::GnuPe) && arg.starts_with("-l") {
        return usize::from(arg == "-l");
    }
    let numeric = matches!(driver, Driver::Native | Driver::Ld | Driver::Gnu | Driver::GnuPe);
    if let Some(operand) = CommonOperand::parse(arg, numeric) {
        return operand.count(next);
    }
    // Apple ld64 implements a separate LC_SOURCE_VERSION value; LLVM lists a flag.
    if matches!(driver, Driver::Macho | Driver::Native) && arg == "-source_version"
        || driver == Driver::Elf && arg == "--section-ordering-file"
    {
        return 1;
    }
    let gnu = matches!(driver, Driver::Ld | Driver::Gnu | Driver::GnuPe);
    if gnu && matches!(arg, "--shuffle-sections" | "-shuffle-sections") {
        // Conventional ld uses LLD's separate glob=seed; explicit BFD
        // and GNU PE accept an optional seed joined to the switch.
        return usize::from(driver == Driver::Ld);
    }
    if arg.len() > 2 && matches!(driver, Driver::GnuPe | Driver::Native) {
        let name = arg.strip_prefix("--").unwrap_or(&arg[1..]);
        let insertion = match pe_search(name) {
            Ok(i) => return usize::from(crate::PE_OPTIONS[i].2),
            Err(i) => i,
        };
        if driver == Driver::GnuPe
            && crate::PE_OPTIONS.get(insertion).is_some_and(|&entry| pe_name(entry).starts_with(name))
            && let Ok(Some(expanded)) = bald_args_spelling::gnu_abbreviation_iter(arg, pe_long_options())
        {
            return operand_count(driver, &expanded, next);
        }
    }
    if driver == Driver::Native && arg == "-thread_count" {
        return 1;
    }
    let declared =
        if gnu && arg.len() > 2 { native_exact::<false>(arg).filter(|(_, mask)| mask & (1 | 4) != 0) } else { None };
    // Native and PE long aliases precede GNU short prefixes (-hVALUE,
    // -oVALUE, -mVALUE). Genuine GNU options retain their own arities.
    if let Some((count, mask)) = declared
        && (driver == Driver::GnuPe && mask & 4 != 0
            || count != 0
                && !bald_args_spelling::known_gnu_long_option(arg)
                && bald_args_spelling::scan::parsed_long_alias(arg))
    {
        return count;
    }
    if gnu && arg.len() > 2 && declared.is_none() && native_operand(driver, arg) {
        return 1;
    }
    if gnu && let Some(count) = bald_args_spelling::scan::gnu_operands(arg) {
        return count;
    }
    let table = match driver {
        Driver::Native | Driver::Ld | Driver::Gnu | Driver::GnuPe => GNU,
        Driver::Elf | Driver::Macho | Driver::Coff | Driver::Mingw => driver.schema(),
    };
    let found = if gnu && arg.len() > 2 {
        declared
    } else if driver == Driver::Native {
        native_exact::<true>(arg)
    } else {
        exact(table, arg.bytes(), driver == Driver::Coff)
    };
    if let Some((count, _)) = found {
        return count;
    }
    if driver == Driver::Native && native_operand(driver, arg) {
        return 1;
    }
    if !driver.llvm() {
        return bald_args_spelling::scan::gnu_operands(arg).unwrap_or(0);
    }
    0
}

#[derive(Default)]
pub struct ResponseOptions {
    pub windows_quoting: Option<bool>,
    pub msvc: bool,
    pub ignore_link_env: bool,
}

pub fn names_lld_link_output(bytes: &[u8]) -> bool {
    bytes.get(..5).is_some_and(|head| head.eq_ignore_ascii_case(b"/out:") || head.eq_ignore_ascii_case(b"-out:"))
}

#[derive(Default)]
pub struct ResponseContext {
    pub automatic: bool,
    pub link_defaults: bool,
    pub pe_frontend: bool,
}

/// Read startup controls before expanding response files. Scan only through
/// the last candidate, and use the argument grammar for its actual position.
pub fn response_options<'a>(
    mut args: impl ExactSizeIterator<Item = &'a str> + DoubleEndedIterator + Clone,
    program: Option<&OsStr>,
    ResponseContext { automatic, link_defaults, pe_frontend }: ResponseContext,
) -> ResponseOptions {
    let msvc = |arg: &str| {
        automatic
            && (names_lld_link_output(arg.as_bytes())
                || link_defaults && arg.starts_with('/') && super::matched(Driver::Coff, arg).is_some())
    };
    let quoting = |arg: &str| match arg {
        "--rsp-quoting" | "-rsp-quoting" => Some(None),
        "--rsp-quoting=posix" | "-rsp-quoting=posix" => Some(Some(false)),
        "--rsp-quoting=windows" | "-rsp-quoting=windows" => Some(Some(true)),
        _ => None,
    };
    let ignore_env =
        |arg: &str| arg.strip_prefix(['/', '-']).is_some_and(|name| name.eq_ignore_ascii_case("lldignoreenv"));
    let startup_control = |arg| quoting(arg).is_some() || msvc(arg);
    let mut result = ResponseOptions::default();
    let last = if link_defaults {
        args.clone().rposition(|arg| startup_control(arg) || ignore_env(arg))
    } else {
        args.clone().rposition(startup_control)
    };
    let Some(last) = last else { return result };
    let flavor = bald_args_spelling::program::flavor(program);
    let origin = ProgramDriver::for_program(program);
    let base = origin.grammar(false);
    let named_wasm = flavor == Some(bald_args_spelling::program::Flavor::Wasm);
    let eligible = !named_wasm && matches!(base, Driver::Native | Driver::Ld | Driver::Gnu | Driver::Elf);
    let default_pe = eligible && default_pe_for_program(program, pe_frontend);
    let infer_macho = base == Driver::Ld;
    let infer_wasm = flavor.is_none() && base != Driver::Gnu;
    let (driver, wasm) = if eligible
        && (default_pe
            || args.clone().any(|arg| {
                pe_candidate(origin, arg)
                    || infer_macho && bald_args_spelling::program::macho_option(arg)
                    || infer_wasm && matches!(arg, "-mwasm32" | "-mwasm64" | "wasm32" | "wasm64" | "wasm")
            })) {
        let args: Vec<_> = args.clone().collect();
        let driver = selected_driver(origin, &args, select_pe(origin, &args, default_pe));
        (driver, infer_wasm && wasm_options(&args, || driver))
    } else {
        (base, named_wasm)
    };
    let mut options = args.by_ref().take(last.saturating_add(2)).peekable();
    while let Some(arg) = options.next() {
        if arg == "--" {
            break;
        }
        result.msvc |= !wasm && driver == Driver::Native && msvc(arg);
        result.ignore_link_env |=
            !wasm && link_defaults && matches!(driver, Driver::Native | Driver::Coff) && ignore_env(arg);
        let count = if wasm {
            usize::from(bald_args_spelling::wasm::separate_value(arg))
        } else {
            operand_count(driver, arg, options.peek().copied())
        };
        // lld-link knows only the joined `--rsp-quoting=`.
        if let Some(mode) = quoting(arg).filter(|_| driver != Driver::Coff || arg.starts_with("--rsp-quoting=")) {
            let mode = mode.or_else(|| match options.peek().copied() {
                Some("posix") => Some(false),
                Some("windows") => Some(true),
                _ => None,
            });
            result.windows_quoting = mode.or(result.windows_quoting);
        }
        for _ in 0..count {
            options.next();
        }
    }
    result
}

pub struct Options<'a, 'arg> {
    args: &'a [&'arg str],
    at: usize,
    driver: Driver,
}
impl<'a, 'arg> Options<'a, 'arg> {
    pub fn new(args: &'a [&'arg str], driver: Driver) -> Self {
        Self { args, at: 0, driver }
    }

    /// Advance a monotone lookahead cursor to a possible group boundary.
    fn reaches(&mut self, target: usize) -> bool {
        let (reached, end) = Self::seek(self.args, self.driver, self.at, target);
        self.at = end;
        reached
    }

    fn seek(args: &'a [&'arg str], driver: Driver, mut at: usize, target: usize) -> (bool, usize) {
        while at < target {
            let mut cursor = Self { args, at, driver };
            if cursor.next().is_none() {
                return (false, cursor.at);
            }
            at = cursor.at;
        }
        (at == target, at)
    }
}
impl<'a, 'arg> Iterator for Options<'a, 'arg> {
    type Item = (&'arg str, &'a [&'arg str]);
    fn next(&mut self) -> Option<Self::Item> {
        let arg = *self.args.get(self.at)?;
        if arg == "--" {
            self.at = self.args.len();
            return None;
        }
        let arity = operand_count(self.driver, arg, self.args.get(self.at + 1).copied());
        let values = value_range(self.at, self.args.len(), arity);
        self.at = values.end;
        Some((arg, &self.args[values]))
    }
}

fn max_operands(driver: Driver) -> usize {
    match driver {
        Driver::Elf => const { table_max(crate::ELF) },
        Driver::Mingw => const { table_max(crate::MINGW) },
        Driver::Macho => const { table_max(crate::MACHO) },
        Driver::Coff => const { table_max(crate::COFF) },
        Driver::Ld | Driver::Gnu | Driver::GnuPe | Driver::Native => const { table_max(GNU) },
    }
}

/// Collect LLD search paths before the first linker script is opened. An
/// operand of another option can itself be spelled like a search option.
pub fn lld_library_paths<'a, 'arg>(args: &'a [&'arg str], driver: Driver) -> impl Iterator<Item = &'arg str> + 'a
where
    'arg: 'a,
{
    let mut options = Options::new(args, driver);
    std::iter::from_fn(move || {
        loop {
            let rest = &args[options.at..];
            let offset = rest.iter().position(|&arg| {
                arg == "--"
                    || arg.starts_with("-L")
                    || arg.starts_with("--library-path")
                    || arg.starts_with("-library-path")
            })?;
            let target = options.at + offset;
            // An option can only own tokens within its operand count. If none of
            // the preceding options can reach this candidate, it starts a new
            // option even if some of those predecessors were themselves operands.
            let mut start = target;
            while may_be_owned(options.at, start, max_operands(driver), |pos| {
                operand_count(driver, args[pos], Some(args[pos + 1]))
            }) {
                start -= 1;
            }
            options.at = start;
            while options.at < target {
                options.next()?;
            }
            if options.at > target {
                continue;
            }
            let (flag, values) = options.next()?;
            let dir = match flag {
                "-L" | "--library-path" | "-library-path" => values.first().copied(),
                _ => flag
                    .strip_prefix("-L")
                    .or_else(|| flag.strip_prefix("--library-path="))
                    .or_else(|| flag.strip_prefix("-library-path=")),
            };
            if dir.is_some() {
                return dir;
            }
        }
    })
}

/// Visit candidate switches through the last possible match, skipping operands.
/// Without a candidate, no grammar lookup or driver selection is needed.
pub fn controls<'a, 'arg>(
    args: &'a [&'arg str],
    selected: impl FnOnce() -> Driver,
    wanted: impl Fn(&str) -> bool + 'a,
) -> impl Iterator<Item = &'arg str> + 'a {
    let end = args.iter().rposition(|arg| wanted(arg)).map_or(0, |at| at + 1);
    let driver = if end <= 1 { Driver::Native } else { selected() };
    Options::new(&args[..end], driver).filter_map(move |(arg, _)| wanted(arg).then_some(arg))
}

pub fn controls_for_program<'a, 'arg>(
    program: Option<&'a OsStr>,
    args: &'a [&'arg str],
    pe_frontend: bool,
    wanted: impl Fn(&str) -> bool + 'a,
) -> impl Iterator<Item = &'arg str> + 'a {
    controls(args, move || driver(program, args, pe_frontend), wanted)
}

#[inline]
fn fatal_option(driver: Driver, arg: &str) -> Option<bool> {
    if driver == Driver::Coff {
        let name =
            arg.strip_prefix("/?").or_else(|| arg.strip_prefix("-?")).or_else(|| arg.strip_prefix(['/', '-']))?;
        if name.eq_ignore_ascii_case("wx") {
            Some(true)
        } else if name.eq_ignore_ascii_case("wx:no") {
            Some(false)
        } else {
            None
        }
    } else {
        match arg {
            "--fatal-warnings" | "-fatal-warnings" | "-fatal_warnings" => Some(true),
            "--no-fatal-warnings" | "-no-fatal-warnings" => Some(false),
            _ => None,
        }
    }
}

/// LLVM's final warning policy applies even to warnings raised while parsing.
/// GNU's warning policy remains positional and is set by the parser itself.
pub fn warning_controls(args: &[&str], driver: Driver, lld: bool) -> (Option<bool>, bool) {
    if !lld && !driver.llvm() {
        return (None, false);
    }
    let quiet = |arg: &str| driver != Driver::Coff && matches!(arg, "-w" | "--no-warnings" | "-no-warnings");
    let wanted = |arg: &str| fatal_option(driver, arg).is_some() || quiet(arg);
    let (mut fatal, mut silent) = (None, false);
    for arg in controls(args, || driver, wanted) {
        if super::validate(driver, arg).is_some() {
            if let Some(on) = fatal_option(driver, arg) {
                fatal = Some(on);
            }
            silent |= quiet(arg);
        }
    }
    (fatal, silent && !(driver == Driver::Macho && fatal == Some(true)))
}

pub fn program_machine(program: Option<&std::ffi::OsStr>) -> Option<u16> {
    let name = bald_args_spelling::program::target(program)?;
    if !name.contains("mingw32") && !name.contains("cygwin") {
        return None;
    }
    Some(match name.split('-').next()? {
        "i386" | "i486" | "i586" | "i686" => 0x14c,
        "x86_64" | "amd64" => 0x8664,
        "aarch64" | "arm64" => 0xaa64,
        _ => return None,
    })
}

pub fn pe_emulation(name: &str) -> bool {
    matches!(name, "i386pep" | "i386pe" | "arm64pe" | "thumb2pe")
}

fn driver(program: Option<&OsStr>, args: &[&str], pe_frontend: bool) -> Driver {
    let origin = ProgramDriver::for_program(program);
    selected_driver(origin, args, select_pe(origin, args, default_pe_for_program(program, pe_frontend)))
}

fn default_pe_for_program(program: Option<&OsStr>, pe_frontend: bool) -> bool {
    if pe_frontend
        && program.is_some_and(|p| bald_args_spelling::names_ld_lld(p) || bald_args_spelling::names_ld_bfd(p))
    {
        return true;
    }
    let environment = program
        .filter(|p| bald_args_spelling::names_ld_bfd(p))
        .and_then(|_| bald_env::get_string(bald_env::Var::LdEmulation));
    configured_pe(program, environment.as_deref())
}

pub fn configured_pe(program: Option<&OsStr>, environment: Option<&str>) -> bool {
    environment.map_or_else(|| program_machine(program).is_some(), |s| pe_emulation(s.strip_prefix("gld").unwrap_or(s)))
}

pub fn selected_driver(origin: ProgramDriver, args: &[&str], pe: bool) -> Driver {
    let chosen = origin.grammar(pe);
    if chosen == Driver::Ld && macho_options(args) { Driver::Macho } else { chosen }
}

/// CPU switches skipped by binutils 2.44's get_emulation before option parsing.
pub fn gnu_cpu_hint(word: &str) -> bool {
    let revision = word.strip_prefix("-mips32").or_else(|| word.strip_prefix("-mips64"));
    matches!(word, "-m486" | "-mips1" | "-mips2" | "-mips3" | "-mips4" | "-mips5")
        || matches!(revision, Some("" | "r2" | "r3" | "r5" | "r6"))
}

/// A visible emulation switch. Its operand borrows the original command line.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EmulationOption<'arg> {
    Named(&'arg str),
    Missing,
}

impl<'arg> EmulationOption<'arg> {
    fn from_group(driver: Driver, (word, values): (&'arg str, &[&'arg str])) -> Option<Self> {
        if word == "-m" {
            return Some(values.first().map_or(Self::Missing, |name| Self::Named(name)));
        }
        if matches!(driver, Driver::Elf | Driver::Mingw) {
            return None;
        }
        let value = joined_emulation(word)?;
        (driver.llvm() || !gnu_cpu_hint(word)).then_some(Self::Named(value))
    }
}

/// GNU diagnoses the last visible emulation before handling help or version.
pub fn gnu_emulation_option<'arg>(args: &[&'arg str]) -> Option<EmulationOption<'arg>> {
    let last = args.iter().rposition(|word| word.starts_with("-m"))?;
    // A final separate -m still owns its following word.
    let end = last.saturating_add(2).min(args.len());
    Options::new(&args[..end], Driver::Gnu).filter_map(|group| EmulationOption::from_group(Driver::Gnu, group)).last()
}

/// GNU ld's ldemul_choose_mode removes a single leading "gld". Keep the
/// early control scans and the parser on the same emulation spelling.
fn emulation_name(origin: ProgramDriver, name: &str) -> &str {
    if matches!(origin, ProgramDriver::Gnu | ProgramDriver::Ld) && matches!(name.as_bytes(), [b'g', b'l', b'd', ..]) {
        name.split_at(3).1
    } else {
        name
    }
}

fn pe_candidate(origin: ProgramDriver, word: &str) -> bool {
    let name = match word.as_bytes() {
        [b'-', b'm', ..] => word.split_at(2).1,
        _ => word,
    };
    pe_emulation(emulation_name(origin, name))
}

/// Emulation the early controls and parser should use, with GNU's prefix removed.
pub fn selected_emulation<'a>(origin: ProgramDriver, args: &[&'a str], default: bool) -> Option<&'a str> {
    Some(emulation_name(origin, selected_pe_override(origin, args, default)?))
}

/// Resolve PE emulation using the grammar in effect at each selector.
pub fn select_pe(origin: ProgramDriver, args: &[&str], default: bool) -> bool {
    selected_emulation(origin, args, default).map_or(default, pe_emulation)
}

/// Last visible selector that can override the default PE grammar, including its exact emulation.
pub fn selected_pe_override<'a>(origin: ProgramDriver, args: &[&'a str], default: bool) -> Option<&'a str> {
    if !args.iter().any(|arg| if default { arg.starts_with("-m") } else { pe_candidate(origin, arg) }) {
        return None;
    }
    let read = |driver, at| {
        let mut options = Options { args, driver, at };
        let choice = options.next().and_then(|group| EmulationOption::from_group(driver, group)).map(|option| {
            let name = match option {
                EmulationOption::Named(name) => Some(name),
                EmulationOption::Missing => None,
            };
            let pe = name.map_or(default, |name| pe_emulation(emulation_name(origin, name)));
            Selection { pe, name }
        });
        (options.at, choice)
    };
    choose(origin, args.len(), default, read, |driver, at, target| Options::seek(args, driver, at, target))
}

struct Selection<T> {
    pe: bool,
    name: Option<T>,
}

// The policy needs only the selected grammar. It carries the raw name
// unchanged, including a missing operand that restores the default.
fn choose<T>(
    origin: ProgramDriver,
    len: usize,
    default: bool,
    read: impl Fn(Driver, usize) -> (usize, Option<Selection<T>>),
    seek: impl Fn(Driver, usize, usize) -> (bool, usize),
) -> Option<T> {
    let mut winner = Selection { pe: default, name: None };
    let mut at = 0;
    let mut cursors = [0, 0];
    while at < len {
        let head = at;
        let (end, choice) = read(origin.grammar(winner.pe), head);
        at = end;
        let Some(next) = choice else { continue };
        // Changing personality cannot make its own selector an operand.
        // Each destination cursor visits a raw word at most once.
        if next.pe != winner.pe {
            let i = usize::from(next.pe);
            let (reached, cursor) = seek(origin.grammar(next.pe), cursors[i], head);
            cursors[i] = cursor;
            if !reached {
                continue;
            }
        }
        winner = next;
        if origin == ProgramDriver::Elf {
            break;
        }
    }
    winner.name
}

pub fn macho_options(args: &[&str]) -> bool {
    let marker = bald_args_spelling::program::macho_option;
    if !args.iter().any(|arg| marker(arg)) {
        return false;
    }
    let mut ld = Options::new(args, Driver::Ld);
    let mut macho = Options::new(args, Driver::Macho);
    while ld.at < args.len() {
        let head = ld.at;
        let Some((arg, _)) = ld.next() else { break };
        if marker(arg) && macho.reaches(head) {
            return true;
        }
    }
    false
}

pub fn chroot_args<'a, 'arg>(
    program: Option<&OsStr>,
    args: &'a [&'arg str],
) -> impl Iterator<Item = &'arg str> + 'a + use<'a, 'arg> {
    chroot_args_with_driver(args, driver(program, args, false))
}

pub fn chroot_args_with_driver<'a, 'arg>(
    args: &'a [&'arg str],
    driver: Driver,
) -> impl Iterator<Item = &'arg str> + 'a {
    let marker = |arg: &str| {
        arg.starts_with('-')
            && (matches!(arg, "--chroot" | "-chroot") || arg.starts_with("--chroot=") || arg.starts_with("-chroot="))
    };
    let active = args.iter().any(|arg| marker(arg));
    let mut options = Options::new(args, driver);
    if !active {
        options.at = args.len();
    }
    options
        .filter(move |(arg, _)| marker(arg))
        .flat_map(|(arg, values)| std::iter::once(arg).chain(values.iter().copied()))
}

#[inline]
pub fn is_wasm_invocation(args: &[&str], program: Option<&OsStr>) -> bool {
    use bald_args_spelling::program::{Flavor, flavor};
    if let Some(flavor) = flavor(program) {
        return flavor == Flavor::Wasm;
    }
    !program.is_some_and(bald_args_spelling::names_ld_bfd) && wasm_options(args, || driver(program, args, false))
}

fn wasm_options(args: &[&str], grammar: impl FnOnce() -> Driver) -> bool {
    let mut previous = "";
    if !args.iter().any(|&arg| {
        let pair = (previous, arg);
        previous = arg;
        matches!(arg, "-mwasm32" | "-mwasm64")
            || matches!(pair, ("-m", "wasm32" | "wasm64") | ("--flavor" | "-flavor", "wasm"))
    }) {
        return false;
    }
    let mut native = Options::new(args, grammar());
    let mut wasm = 0;
    while native.at < args.len() {
        let head = native.at;
        let Some((arg, values)) = native.next() else { break };
        if matches!(arg, "-mwasm32" | "-mwasm64")
            || matches!(
                (arg, values.first().copied()),
                ("-m", Some("wasm32" | "wasm64")) | ("--flavor" | "-flavor", Some("wasm"))
            )
        {
            // The selector must still be a switch in the grammar it selects.
            while wasm < head {
                if args[wasm] == "--" {
                    return false;
                }
                wasm = value_range(wasm, args.len(), usize::from(bald_args_spelling::wasm::separate_value(args[wasm])))
                    .end;
            }
            if wasm == head {
                return true;
            }
        }
    }
    false
}
