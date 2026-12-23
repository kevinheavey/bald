//! Identify options without interpreting their operands as new switches.
use crate::{Driver, GNU, ProgramDriver};
use bald_args_spelling::scan::{CommonOperand, ResponseQuoting, gnu_operands, joined_emulation, parsed_long_alias};
use bald_driver_option_bounds::{may_be_owned, value_range, wasm};
use bald_driver_options_trie::{exact, sorted, table_max};
use std::ffi::OsStr;

fn native_exact<const COFF_FLAGS: bool>(arg: &str) -> Option<(usize, u8)> {
    exact(GNU, arg.bytes(), false).or_else(|| {
        if COFF_FLAGS && super::matched(Driver::Coff, arg).is_some() {
            return Some((0, 0));
        }
        parsed_long_alias(arg).then(|| exact(GNU, std::iter::once(b'-').chain(arg.bytes()), false)).flatten()
    })
}

fn long_name(arg: &str) -> &str {
    let single = arg.strip_prefix('-').unwrap_or(arg);
    single.strip_prefix('-').unwrap_or(single)
}

#[cold]
fn native_operand(driver: Driver, arg: &str) -> bool {
    let Ok(alias) = sorted::find(crate::NATIVE_NAMES, crate::NATIVE, long_name(arg)) else { return false };
    arg.starts_with("--")
        || (alias || parsed_long_alias(arg))
            && (driver != Driver::Native || super::matched(Driver::Coff, arg).is_none())
}

pub fn pe_long_options() -> impl Iterator<Item = &'static str> + Clone {
    crate::PE_OPTIONS.iter().map(|&row| sorted::name(crate::PE_NAMES, row))
}

pub fn pe_arity(name: &str) -> Option<usize> {
    Some(usize::from(sorted::find(crate::PE_NAMES, crate::PE_OPTIONS, name).ok()?))
}

fn table_exact(driver: Driver, arg: &str) -> Option<(usize, u8)> {
    if driver.llvm() {
        return exact(driver.schema(), arg.bytes(), driver == Driver::Coff);
    }
    exact(GNU, arg.bytes(), false)
}

fn pe_operands(driver: Driver, arg: &str) -> Option<usize> {
    let name = long_name(arg);
    let i = match sorted::find(crate::PE_NAMES, crate::PE_OPTIONS, name) {
        Ok(arity) => return Some(usize::from(arity)),
        Err(i) => i,
    };
    if driver == Driver::GnuPe && sorted::name(crate::PE_NAMES, *crate::PE_OPTIONS.get(i)?).starts_with(name) {
        // A two-dash fallback can select a GNU name such as
        // --format. Prefer the PE declaration when both tables know it.
        let (full, count) = bald_args_spelling::scan::expanded_arity(arg, pe_long_options())?;
        return Some(pe_arity(full).unwrap_or(count));
    }
    None
}

fn prefix_count(driver: Driver, arg: &str) -> Option<usize> {
    if driver == Driver::Coff {
        return None;
    }
    match arg {
        "-L" | "-o" => Some(1),
        "--export" if driver == Driver::Gnu => Some(0),
        "-m" => Some(usize::from(driver != Driver::Macho)),
        joined if joined.starts_with("-L") => Some(0),
        joined if driver == Driver::Gnu && joined_emulation(joined).is_some() => Some(0),
        // GNU rewrites -lNAME as a library input before long-option lookup.
        w if matches!(driver, Driver::Ld | Driver::Gnu | Driver::GnuPe) && w.starts_with("-l") => {
            Some(usize::from(matches!(w, "-l")))
        }
        _ => None,
    }
}

/// Separate words owned by this head before truncation at EOF.
pub fn operand_count(driver: Driver, arg: &str, next: Option<&str>) -> usize {
    if !arg.starts_with('-') || arg.contains('=') {
        return 0;
    }
    if let Some(count) = prefix_count(driver, arg) {
        return count;
    }
    if let Some(operand) = CommonOperand::parse(arg, !driver.llvm()) {
        return operand.count(next);
    }
    // Apple ld64 implements a separate LC_SOURCE_VERSION value; LLVM lists a flag.
    match (driver, arg) {
        (Driver::Macho | Driver::Native, "-source_version") | (Driver::Elf, "--section-ordering-file") => 1,
        _ => remaining(driver, arg),
    }
}

fn remaining(driver: Driver, arg: &str) -> usize {
    let gnu = matches!(driver, Driver::Ld | Driver::Gnu | Driver::GnuPe);
    if gnu && matches!(arg, "--shuffle-sections" | "-shuffle-sections") {
        // Conventional ld uses LLD's separate glob=seed; explicit BFD
        // and GNU PE accept an optional seed joined to the switch.
        return usize::from(driver == Driver::Ld);
    }
    let pe = arg.len() > 2 && matches!(driver, Driver::GnuPe | Driver::Native);
    if pe && let Some(count) = pe_operands(driver, arg) {
        return count;
    }
    if driver == Driver::Native {
        return native_count(arg);
    }
    if gnu && arg.len() > 2 {
        return gnu_long(driver, arg);
    }
    if gnu && let Some(n) = gnu_operands(arg) {
        return n;
    }
    table_exact(driver, arg).unwrap_or((0, 0)).0
}

fn native_count(arg: &str) -> usize {
    if matches!(arg, "-thread_count") {
        return 1;
    }
    if let Some((n, _)) = native_exact::<true>(arg) {
        return n;
    }
    if native_operand(Driver::Native, arg) { 1 } else { gnu_operands(arg).unwrap_or(0) }
}

// Native and PE long aliases precede GNU short prefixes (-hVALUE,
// -oVALUE, -mVALUE). Genuine GNU options retain their own arities.
fn gnu_long(driver: Driver, arg: &str) -> usize {
    let (count, mask) = native_exact::<false>(arg).unwrap_or((0, 0));
    let declared = mask & (1 | 4) != 0;
    if declared {
        if driver == Driver::GnuPe && mask & 4 != 0
            || count != 0 && !bald_args_spelling::known_gnu_long_option(arg) && parsed_long_alias(arg)
        {
            return count;
        }
    } else if native_operand(driver, arg) {
        return 1;
    }
    gnu_operands(arg).unwrap_or(if declared { count } else { 0 })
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
    let ignore_env =
        |arg: &str| arg.strip_prefix(['/', '-']).is_some_and(|name| name.eq_ignore_ascii_case("lldignoreenv"));
    let startup_control = |arg| ResponseQuoting::parse(arg, false).is_some() || msvc(arg);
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
        if let Some(mode) = ResponseQuoting::parse(arg, driver == Driver::Coff) {
            result.windows_quoting = mode.update(result.windows_quoting, options.peek().copied());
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

    fn selection(mut self, origin: ProgramDriver, default: bool) -> (usize, Option<Selection<&'arg str>>) {
        let Some(group) = self.next() else { return (self.at, None) };
        let Some(option) = EmulationOption::from_group(self.driver, group) else { return (self.at, None) };
        let name = option.name();
        let pe = name.map_or(default, |name| pe_emulation(emulation_name(origin, name)));
        (self.at, Some(Selection { pe, name }))
    }

    /// Advance a monotone lookahead cursor to a possible group boundary.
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
    std::iter::from_fn(move || next_library_path(&mut options))
}

fn next_library_path<'arg>(options: &mut Options<'_, 'arg>) -> Option<&'arg str> {
    let (mut found, mut at) = (false, options.at);
    while !found && at < options.args.len() {
        (found, at) = search_step(options.args, options.driver, at);
    }
    options.at = at;
    let (flag, values) = options.next()?;
    search_directory(flag, values)
}

/// Whether the next word that could be a search option starts one that names
/// a directory, and its position or else the end of the option that owns it.
fn search_step(args: &[&str], driver: Driver, at: usize) -> (bool, usize) {
    let target = next_search(args, at);
    if target == args.len() {
        return (false, target);
    }
    let (reached, at) = Options::seek(args, driver, restart(args, driver, at, target), target);
    if !reached {
        return (false, at);
    }
    let mut options = Options { args, at, driver };
    let Some((flag, values)) = options.next() else { return (false, options.at) };
    let names = search_directory(flag, values).is_some();
    (names, if names { at } else { options.at })
}

/// The next word that could be a search option or end the options, or the length.
fn next_search(args: &[&str], mut at: usize) -> usize {
    while at < args.len() && !may_search(args, at) {
        at += 1;
    }
    at
}

fn may_search(args: &[&str], at: usize) -> bool {
    let arg = args[at];
    arg == "--" || arg.starts_with("-L") || arg.starts_with("--library-path") || arg.starts_with("-library-path")
}

/// A position where some option starts, as close to `target` as can be told
/// without a scan from `floor`. An option can only own tokens within its operand
/// count. If none of the preceding options can reach a word, it starts a new
/// option even if some of those predecessors were themselves operands.
fn restart(args: &[&str], driver: Driver, floor: usize, target: usize) -> usize {
    let maximum = max_operands(driver);
    let mut start = target;
    while owned_by_earlier(args, driver, floor, maximum, start) {
        start -= 1;
    }
    start
}

fn owned_by_earlier(args: &[&str], driver: Driver, floor: usize, maximum: usize, at: usize) -> bool {
    may_be_owned(floor, at, maximum, |pos| operand_count(driver, args[pos], Some(args[pos + 1])))
}

fn search_directory<'arg>(flag: &'arg str, values: &[&'arg str]) -> Option<&'arg str> {
    if matches!(flag, "-L" | "--library-path" | "-library-path") {
        return values.first().copied();
    }
    if let Some(dir) = flag.strip_prefix("-L") {
        return Some(dir);
    }
    if let Some(dir) = flag.strip_prefix("--library-path=") {
        return Some(dir);
    }
    flag.strip_prefix("-library-path=")
}

fn control_driver(end: usize, selected: impl FnOnce() -> Driver) -> Driver {
    if end <= 1 { Driver::Native } else { selected() }
}

/// Visit candidate switches through the last possible match, skipping operands.
/// Without a candidate, no grammar lookup or driver selection is needed.
pub fn controls<'a, 'arg>(
    args: &'a [&'arg str],
    selected: impl FnOnce() -> Driver,
    wanted: impl Fn(&str) -> bool + 'a,
) -> impl Iterator<Item = &'arg str> + 'a {
    let end = args.iter().rposition(|arg| wanted(arg)).map_or(0, |at| at + 1);
    let driver = control_driver(end, selected);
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
    let (fatal, silent) = controls(args, || driver, wanted).fold((None, false), |(fatal, silent), arg| {
        if super::validate(driver, arg).is_some() {
            (fatal_option(driver, arg).or(fatal), silent | quiet(arg))
        } else {
            (fatal, silent)
        }
    });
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
        "arm64ec" => 0xa641,
        _ => return None,
    })
}

pub fn pe_emulation(name: &str) -> bool {
    matches!(name, "i386pep" | "i386pe" | "arm64pe" | "arm64ecpe" | "thumb2pe")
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
    bald_args_spelling::scan::gnu_cpu_hint(word)
}

/// A visible emulation switch. Its operand borrows the original command line.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EmulationOption<'arg> {
    Named(&'arg str),
    Missing,
}

impl<'arg> EmulationOption<'arg> {
    fn name(self) -> Option<&'arg str> {
        let Self::Named(name) = self else { return None };
        Some(name)
    }

    fn from_group(driver: Driver, (word, values): (&'arg str, &[&'arg str])) -> Option<Self> {
        if word == "-m" {
            return Some(match values.first() {
                Some(name) => Self::Named(name),
                None => Self::Missing,
            });
        }
        if driver == Driver::Elf || driver == Driver::Mingw {
            return None;
        }
        let value = joined_emulation(word)?;
        if driver.llvm() {
            return Some(Self::Named(value));
        }
        (!gnu_cpu_hint(word)).then_some(Self::Named(value))
    }
}

/// GNU diagnoses the last visible emulation before handling help or version.
pub fn gnu_emulation_option<'arg>(args: &[&'arg str]) -> Option<EmulationOption<'arg>> {
    let last = args.iter().rposition(|word| word.starts_with("-m"))?;
    // A final separate -m still owns its following word.
    let end = last.saturating_add(2).min(args.len());
    let args = &args[..end];
    let (mut at, mut selected) = (0, None);
    while at < end {
        let (selects, next) = selects_emulation(args, at);
        if selects {
            selected = Some(at);
        }
        at = next;
    }
    EmulationOption::from_group(Driver::Gnu, Options { args, at: selected?, driver: Driver::Gnu }.next()?)
}

fn selects_emulation(args: &[&str], at: usize) -> (bool, usize) {
    let mut options = Options { args, at, driver: Driver::Gnu };
    let Some(group) = options.next() else { return (false, options.at) };
    (EmulationOption::from_group(Driver::Gnu, group).is_some(), options.at)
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
    let candidate = |s: &&str| if default { matches!(s.as_bytes(), [b'-', b'm', ..]) } else { pe_candidate(origin, s) };
    if args.iter().any(candidate) { visible_override(origin, args, default) } else { None }
}

fn visible_override<'a>(origin: ProgramDriver, args: &[&'a str], default: bool) -> Option<&'a str> {
    let read = |driver, at| Options { args, driver, at }.selection(origin, default);
    choose(origin, args.len(), default, read, |driver, at, target| Options::seek(args, driver, at, target))
}

struct Selection<T> {
    pe: bool,
    name: Option<T>,
}

// Only the PE bit selects the grammar. Keep the raw name, including a missing final operand.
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
    use bald_args_spelling::program::macho_option as marker;
    if !args.iter().any(|arg| marker(arg)) {
        return false;
    }
    // Both cursors move forward. A marker must be a head in both grammars.
    let (mut at, mut macho) = (0, 0);
    while at < args.len() {
        let mut ld = Options { args, at, driver: Driver::Ld };
        let Some((arg, _)) = ld.next() else { break };
        if marker(arg) {
            let (reached, end) = Options::seek(args, Driver::Macho, macho, at);
            if reached {
                return true;
            }
            macho = end;
        }
        at = ld.at;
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
    wasm_selected(
        args,
        bald_args_spelling::program::flavor(program),
        || program.is_some_and(bald_args_spelling::names_ld_bfd),
        || driver(program, args, false),
    )
}

fn wasm_group(mut options: Options<'_, '_>) -> Option<(bool, usize)> {
    let (arg, values) = options.next()?;
    Some((wasm::marker(arg, values.first().copied()), options.at))
}

fn wasm_selected(
    args: &[&str],
    flavor: Option<bald_args_spelling::program::Flavor>,
    bfd: impl FnOnce() -> bool,
    grammar: impl FnOnce() -> Driver,
) -> bool {
    if let Some(flavor) = flavor {
        return matches!(flavor, bald_args_spelling::program::Flavor::Wasm);
    }
    !bfd() && wasm_options(args, grammar)
}

fn wasm_options(args: &[&str], grammar: impl FnOnce() -> Driver) -> bool {
    if !wasm::possible(args) {
        return false;
    }
    let (driver, mut at, mut wasm) = (grammar(), 0, 0);
    while at < args.len() {
        let Some((marker, next)) = wasm_group(Options { args, driver, at }) else { break };
        if marker {
            // The selector must still be a switch in the grammar it selects.
            let (reached, end) = wasm::seek(args, wasm, at);
            if reached {
                return true;
            }
            wasm = end;
        }
        at = next;
    }
    false
}

/// `restart` looks back no further than this maximum.
#[test]
fn no_option_owns_more_words_than_its_driver_maximum() {
    let tables = [
        include_str!("elf.txt"),
        include_str!("macho.txt"),
        include_str!("coff.txt"),
        include_str!("mingw.txt"),
        include_str!("native.txt"),
        include_str!("gnu-pe.txt"),
        include_str!("../../bald-args-spelling/src/gnu-options.txt"),
        include_str!("../../bald-args-spelling/src/parsed-options.txt"),
    ];
    let names = tables.iter().flat_map(|table| table.lines()).filter(|line| !line.starts_with('#'));
    let names =
        names.flat_map(str::split_whitespace).chain(["-m", "-o", "-L", "-G", "-l", "--threads", "--rsp-quoting"]);
    let spellings: Vec<_> = names
        .flat_map(|name| {
            let bare = name.trim_start_matches('-');
            [name.to_owned(), format!("-{bare}"), format!("--{bare}"), format!("/{bare}"), format!("{name}x")]
        })
        .collect();
    for driver in [Driver::Native, Driver::Gnu, Driver::Ld, Driver::GnuPe, Driver::Elf, Driver::Macho, Driver::Mingw] {
        for word in &spellings {
            for next in [None, Some("1"), Some("name")] {
                assert!(operand_count(driver, word, next) <= max_operands(driver), "{driver:?} {word} {next:?}");
            }
        }
    }
}
