pub mod input_errors;
#[cfg(unix)]
mod terminal;

use bald_par::Mutex;
use std::sync::atomic::{AtomicBool, AtomicU8, AtomicU64, AtomicUsize, Ordering};

pub const KEPT_SONAME: &str = "SONAME must not be empty string; keeping previous one";
pub const IGNORED_SONAME: &str = "SONAME must not be empty string; ignored";

/// Resolve the last diagnostic color setting before the positional separator.
pub fn requested_color(args: &[&str]) -> bool {
    color_from(args.iter().copied().take_while(|arg| *arg != "--"))
}

/// Resolve early error color using the selected frontend's operand grammar.
/// Scan only through the last candidate and do no grammar work without one.
pub fn color_mode_with_operands(args: &[&str], separate_value: impl Fn(&str) -> bool) -> ColorMode {
    let Some(last) = args.iter().rposition(|arg| requested(arg).is_some()) else { return ColorMode::Auto };
    let mut mode = ColorMode::Auto;
    let mut operand = false;
    for (at, arg) in args.iter().copied().enumerate() {
        if operand {
            operand = false;
        } else if arg == "--" {
            break;
        } else {
            if let Some(request) = requested(arg) {
                mode = request;
            }
            operand = at != last && separate_value(arg);
        }
        if at == last {
            break;
        }
    }
    mode
}

/// The mode a color option asks for. An unrecognized value leaves the choice
/// to the terminal.
fn requested(arg: &str) -> Option<ColorMode> {
    let value = color_value(arg)?;
    Some(ColorMode::parse(value).unwrap_or(ColorMode::Auto))
}

/// The supported values of a diagnostic color option.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u8)]
pub enum ColorMode {
    Never,
    Always,
    Auto,
}

impl ColorMode {
    #[inline]
    pub fn parse(value: &str) -> Option<Self> {
        match value {
            "always" => Some(Self::Always),
            "never" => Some(Self::Never),
            "auto" => Some(Self::Auto),
            _ => None,
        }
    }

    #[inline]
    pub fn enabled(self) -> bool {
        self.resolved(|| {
            let on_terminal = std::io::IsTerminal::is_terminal(&std::io::stderr());
            #[cfg(unix)]
            {
                on_terminal && terminal::has_colors()
            }
            #[cfg(not(unix))]
            {
                on_terminal
            }
        })
    }

    /// Only an automatic choice asks `detect`.
    #[inline]
    fn resolved(self, detect: impl FnOnce() -> bool) -> bool {
        match self {
            Self::Always => true,
            Self::Never => false,
            Self::Auto => detect(),
        }
    }
}

/// Extract the requested mode, including an unrecognized value that a later option can replace.
#[inline]
pub fn color_value(arg: &str) -> Option<&str> {
    match arg {
        "--color-diagnostics" | "-color-diagnostics" => Some("always"),
        "--no-color-diagnostics" | "-no-color-diagnostics" => Some("never"),
        _ => arg.strip_prefix("--color-diagnostics=").or_else(|| arg.strip_prefix("-color-diagnostics=")),
    }
}

/// Recognize settings before consulting a command's operand grammar.
#[inline]
pub fn is_color_option(arg: &str) -> bool {
    color_value(arg).and_then(ColorMode::parse).is_some()
}

/// Resolve color from option tokens supplied by the selected grammar.
pub fn color_from<'a>(args: impl Iterator<Item = &'a str>) -> bool {
    args.filter_map(color_value).filter_map(ColorMode::parse).last().is_some_and(ColorMode::enabled)
}

/// Which facts a structural ELF relink must preserve to repeat a warning.
/// Messages without an explicit dependency require unchanged inputs.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WarningDependency {
    Unknown,
    Command,
    StackContributors,
    CommonResolution,
}

pub struct RetainedDiagnostic {
    pub text: String,
    pub dependency: WarningDependency,
}

/// Per-link warning and diagnostic policy.
pub struct Diagnostics {
    warnings: AtomicU64,
    fatal_warning_baseline: AtomicU64,
    /// lld's `--fatal-warnings` (`/WX`): warnings are reported as errors.
    fatal: AtomicBool,
    recoverable_errors: AtomicBool,
    error_dependencies: AtomicBool,
    /// GNU `--noinhibit-exec` itself: `-w` keeps output past errors it
    /// silences, but not past `--fatal-warnings`.
    forced_output: AtomicBool,
    retained: Mutex<Option<Vec<RetainedDiagnostic>>>,
    /// Retain messages without printing or counting them: see [`Self::held`].
    held: bool,
    color: AtomicU8,
    quiet: AtomicBool,
    // Bit 0 enables demangling; bit 1 selects LLVM rather than GNU spelling.
    name_style: AtomicU8,
    error_limit: AtomicUsize,
    /// `--warn-backrefs`, and the `--warn-backrefs-exclude` globs.
    backrefs: AtomicBool,
    backrefs_exclude: Mutex<Vec<String>>,
    /// See [`Self::warn_later`].
    later: Mutex<Vec<(u64, String)>>,
}

/// GNU force_make_executable lets a completed ELF link publish even after fatal warnings.
pub fn warnings_block_output(fatal: bool, count: u64, gnu_force_output: bool) -> bool {
    fatal && count != 0 && !gnu_force_output
}

impl Default for Diagnostics {
    fn default() -> Self {
        Self {
            warnings: AtomicU64::new(0),
            fatal_warning_baseline: AtomicU64::new(0),
            fatal: AtomicBool::new(false),
            recoverable_errors: AtomicBool::new(false),
            error_dependencies: AtomicBool::new(false),
            forced_output: AtomicBool::new(false),
            retained: Mutex::new(None),
            held: false,
            color: AtomicU8::new(ColorMode::Never as u8),
            quiet: AtomicBool::new(false),
            // ld and mold demangle symbol names in diagnostics by default.
            name_style: AtomicU8::new(1),
            error_limit: AtomicUsize::new(20),
            backrefs: AtomicBool::new(false),
            backrefs_exclude: Mutex::new(Vec::new()),
            later: Mutex::new(Vec::new()),
        }
    }
}

impl Diagnostics {
    /// Report something the link survived. `--fatal-warnings` relies on every
    /// warning going through this value.
    pub fn warn(&self, what: std::fmt::Arguments<'_>) {
        self.warn_with_dependency(what, WarningDependency::Unknown);
    }

    /// A warning from parallel work: [`Self::report_later`] prints these in
    /// the order of `position`, not in that of the threads.
    #[cold]
    pub fn warn_later(&self, position: u64, what: std::fmt::Arguments<'_>) {
        let text = what.to_string();
        self.later.with(move |later| later.push((position, text)));
    }

    /// Report what one stretch of parallel work gave to [`Self::warn_later`].
    pub fn report_later(&self) {
        let mut later = self.later.with(std::mem::take);
        later.sort_by_key(|&(position, _)| position);
        for (_, text) in later {
            self.warn(format_args!("{text}"));
        }
    }

    pub fn warn_with_dependency(&self, what: std::fmt::Arguments<'_>, dependency: WarningDependency) {
        self.emit::<true, false>(what, dependency);
    }

    /// A warning GNU ld's BFD library prints through its own error handler
    /// (an executable stack, an RWX LOAD segment, an allocated section in no
    /// segment). GNU `-w` sets only ld's `config.no_warnings`, which silences
    /// ld's `einfo` messages: these still print, and `--fatal-warnings` still
    /// counts them (GNU ld 2.44). LLD's `--no-warnings` silences them as any.
    pub fn bfd_warning(&self, what: std::fmt::Arguments<'_>, dependency: WarningDependency) {
        self.emit::<true, true>(what, dependency);
    }

    /// A warning of ld.lld's MinGW driver itself. `--fatal-warnings` leaves
    /// it one: the driver only passes the option on to lld-link.
    #[cold]
    pub fn mingw_driver_warning(&self, what: std::fmt::Arguments<'_>) {
        if !self.silenced() {
            self.warnings.fetch_add(1, Ordering::Relaxed);
            self.fatal_warning_baseline.fetch_add(1, Ordering::Relaxed);
            self.write_message(true, what);
        }
    }

    /// GNU's retained error is suppressible, but is not a fatal-warning input.
    pub fn recovered_error(&self, what: std::fmt::Arguments<'_>) {
        self.emit::<false, false>(what, WarningDependency::Unknown);
    }

    /// Keep what a compiler this link ran has printed itself, for a relink
    /// that need not run it to print again as it was.
    #[cold]
    pub fn retain_printed(&self, text: &str) {
        self.retained.with(|retained| {
            if let Some(messages) = retained.as_mut() {
                let text = format!("{PRINTED}{text}");
                messages.push(RetainedDiagnostic { text, dependency: WarningDependency::Unknown });
            }
        });
    }

    pub fn replay_warning(&self, text: &str) {
        self.replay(text, WarningDependency::Unknown);
    }

    fn replay(&self, text: &str, dependency: WarningDependency) {
        if let Some(text) = text.strip_prefix(RECOVERED_ERROR) {
            self.emit::<false, false>(format_args!("{text}"), dependency);
        } else if let Some(text) = text.strip_prefix(BFD_WARNING) {
            self.bfd_warning(format_args!("{text}"), dependency);
        } else if let Some(text) = text.strip_prefix(PRINTED) {
            let _ = std::io::Write::write_all(&mut std::io::stderr().lock(), text.as_bytes());
        } else {
            self.warn_with_dependency(format_args!("{text}"), dependency);
        }
    }

    #[cold]
    fn emit<const WARNING: bool, const BFD: bool>(&self, what: std::fmt::Arguments<'_>, dependency: WarningDependency) {
        let warning = WARNING;
        if self.quiet.load(Ordering::Relaxed) && (!BFD || self.name_style.load(Ordering::Relaxed) & 2 != 0) {
            return;
        }
        if warning && !self.held {
            self.warnings.fetch_add(1, Ordering::Relaxed);
        }
        // `Arguments` is not `Send`: format outside the lock, and only when
        // retaining.
        if self.retained.with(|retained| retained.is_some()) {
            let message = match (warning, BFD) {
                (true, false) => what.to_string(),
                (true, true) => format!("{BFD_WARNING}{what}"),
                (false, _) => format!("{RECOVERED_ERROR}{what}"),
            };
            self.retained.with(|retained| {
                if let Some(messages) = retained.as_mut() {
                    messages.push(RetainedDiagnostic { text: message, dependency });
                }
            });
        }
        if self.held {
            return;
        }
        // lld prints a warning `--fatal-warnings` made an error as one.
        let warning = warning && !self.fatal.load(Ordering::Relaxed);
        self.write_message(warning, what);
    }

    /// An input error is fatal even when the linker is silencing warnings.
    #[cold]
    pub fn input_error(&self, what: std::fmt::Arguments<'_>) {
        self.write_message(false, what);
    }

    fn write_message(&self, warning: bool, what: std::fmt::Arguments<'_>) {
        let prefix = match (warning, self.color_enabled()) {
            (true, true) => "bald: \x1b[1;35mwarning:\x1b[0m ",
            (true, false) => "bald: warning: ",
            (false, true) => "bald: \x1b[1;31merror:\x1b[0m ",
            (false, false) => "bald: error: ",
        };
        // Input labels carry native names in their link-internal encoding.
        let text = format!("{prefix}{what}\n");
        let text = bald_input_file_name::restore(text.as_bytes());
        let _ = std::io::Write::write_all(&mut std::io::stderr().lock(), &text);
    }

    /// The same policy for work that may be done over, such as a layout pass:
    /// its messages wait in [`Self::take_retained_diagnostics`] for
    /// [`Self::report`], or go unreported with a result nobody uses.
    pub fn held(&self) -> Self {
        let flag = |value: &AtomicBool| AtomicBool::new(value.load(Ordering::Relaxed));
        Self {
            fatal: flag(&self.fatal),
            recoverable_errors: flag(&self.recoverable_errors),
            error_dependencies: flag(&self.error_dependencies),
            forced_output: flag(&self.forced_output),
            retained: Mutex::new(Some(Vec::new())),
            held: true,
            color: AtomicU8::new(self.color.load(Ordering::Relaxed)),
            quiet: flag(&self.quiet),
            name_style: AtomicU8::new(self.name_style.load(Ordering::Relaxed)),
            error_limit: AtomicUsize::new(self.error_limit()),
            ..Self::default()
        }
    }

    /// Report messages another value [`Self::held`] back.
    pub fn report(&self, messages: Vec<RetainedDiagnostic>) {
        for RetainedDiagnostic { text, dependency } in messages {
            self.replay(&text, dependency);
        }
    }

    /// Report everything about `held`'s work, which failed.
    pub fn report_failure(&self, held: &Self) {
        self.set_error_dependencies(held.error_dependencies());
        self.report(held.take_retained_diagnostics());
    }

    /// Retain warnings for replay by a successful incremental link.
    pub fn retain_warnings(&self) {
        self.retained.with(|retained| *retained = Some(Vec::new()));
    }

    pub fn take_retained_warnings(&self) -> Vec<String> {
        self.take_retained_diagnostics().into_iter().map(|message| message.text).collect()
    }

    pub fn take_retained_diagnostics(&self) -> Vec<RetainedDiagnostic> {
        self.retained.with(|retained| retained.take()).unwrap_or_default()
    }

    pub fn set_color(&self, mode: ColorMode) {
        self.color.store(mode as u8, Ordering::Relaxed);
    }

    /// Resolve automatic color on the first diagnostic of this link.
    pub fn color_enabled(&self) -> bool {
        self.resolve_color(|| ColorMode::Auto.enabled())
    }

    fn resolve_color(&self, detect: impl FnOnce() -> bool) -> bool {
        let mode = self.color.load(Ordering::Relaxed);
        if mode != ColorMode::Auto as u8 {
            return mode == ColorMode::Always as u8;
        }
        let enabled = detect();
        let resolved = if enabled { ColorMode::Always } else { ColorMode::Never };
        match self.color.compare_exchange(mode, resolved as u8, Ordering::Relaxed, Ordering::Relaxed) {
            Ok(_) => enabled,
            Err(current) => current == ColorMode::Always as u8,
        }
    }

    /// `-w`/`--no-warnings`: stop displaying and counting warnings.
    pub fn silence(&self) {
        self.quiet.store(true, Ordering::Relaxed);
    }

    /// ld64's fatal-warning policy takes precedence over its quiet switch.
    pub fn resume_warnings(&self) {
        self.quiet.store(false, Ordering::Relaxed);
    }

    /// Whether `-w`/`--no-warnings` silenced warnings.
    pub fn silenced(&self) -> bool {
        self.quiet.load(Ordering::Relaxed)
    }

    /// `--demangle` / `--no-demangle`.
    pub fn set_demangle(&self, enabled: bool) {
        let style = self.name_style.load(Ordering::Relaxed);
        self.name_style.store((style & !1) | u8::from(enabled), Ordering::Relaxed);
    }

    pub fn demangles(&self) -> bool {
        self.name_style.load(Ordering::Relaxed) & 1 != 0
    }

    /// Configure the frontend before diagnostic-producing workers start.
    pub fn set_lld(&self, lld: bool) {
        let style = self.name_style.load(Ordering::Relaxed);
        self.name_style.store((style & !2) | (u8::from(lld) << 1), Ordering::Relaxed);
    }

    /// A symbol name as a diagnostic should show it.
    pub fn symbol<'a>(&self, name: &'a [u8]) -> std::borrow::Cow<'a, str> {
        let style = self.name_style.load(Ordering::Relaxed);
        symbol_name(name, style & 1 != 0, style & 2 != 0)
    }

    /// GNU enables fatal warnings from this point in the command line.
    /// ld.lld's `--fatal-warnings` and lld-link's `/WX`: report each warning
    /// as an error, as lld does; GNU ld keeps calling them warnings.
    pub fn report_warnings_as_errors(&self) {
        self.fatal.store(true, Ordering::Relaxed);
    }

    pub fn warnings_are_errors(&self) -> bool {
        self.fatal.load(Ordering::Relaxed)
    }

    pub fn begin_fatal_warnings(&self) {
        self.fatal_warning_baseline.store(self.warnings(), Ordering::Relaxed);
    }

    /// Warn for each empty `-soname` after another name. The flags say whether warnings were fatal by then. Return whether any was.
    pub fn keep_names(&self, fatal: &[bool]) -> bool {
        let first = fatal.iter().position(|&fatal| fatal);
        for index in 0..fatal.len() {
            if first == Some(index) {
                self.begin_fatal_warnings();
            }
            self.warn(format_args!("{KEPT_SONAME}"));
        }
        first.is_some()
    }

    pub fn fatal_warnings(&self) -> u64 {
        self.warnings().saturating_sub(self.fatal_warning_baseline.load(Ordering::Relaxed))
    }

    pub fn allow_recovered_errors(&self) {
        self.recoverable_errors.store(true, Ordering::Relaxed);
    }

    /// The reference linker reaches its dependency writer even on an
    /// error at this stage. Each link attempt has its own diagnostics.
    pub fn set_error_dependencies(&self, report: bool) {
        self.error_dependencies.store(report, Ordering::Relaxed);
    }

    pub fn error_dependencies(&self) -> bool {
        self.error_dependencies.load(Ordering::Relaxed)
    }

    /// GNU `--noinhibit-exec`: publish the output even after fatal warnings.
    pub fn force_output(&self) {
        self.forced_output.store(true, Ordering::Relaxed);
    }

    pub fn forces_output(&self) -> bool {
        self.forced_output.load(Ordering::Relaxed)
    }

    pub fn recovering_errors(&self) -> bool {
        self.recoverable_errors.load(Ordering::Relaxed)
    }

    pub fn warnings(&self) -> u64 {
        self.warnings.load(Ordering::Relaxed)
    }

    /// `--warn-backrefs` / `--no-warn-backrefs`.
    pub fn set_warn_backrefs(&self, enabled: bool) {
        self.backrefs.store(enabled, Ordering::Relaxed);
    }

    /// Whether `--warn-backrefs` is in force.
    pub fn warns_backrefs(&self) -> bool {
        self.backrefs.load(Ordering::Relaxed)
    }

    /// `--warn-backrefs-exclude=<glob>`.
    pub fn exclude_backrefs(&self, glob: &str) {
        let glob = glob.to_string();
        self.backrefs_exclude.with(|globs| globs.push(glob));
    }

    /// Every `--warn-backrefs-exclude` glob, whether or not reporting is on.
    pub fn backrefs_exclude_globs(&self) -> Vec<String> {
        self.backrefs_exclude.with(|globs| globs.clone())
    }

    /// The globs naming members not to report, under `--warn-backrefs`.
    pub fn backrefs_exclude(&self) -> Option<Vec<String>> {
        self.backrefs_exclude.with(|globs| self.backrefs.load(Ordering::Relaxed).then(|| globs.clone()))
    }

    /// Zero means all messages, as it does in lld.
    pub fn set_error_limit(&self, limit: usize) {
        self.error_limit.store(limit, Ordering::Relaxed);
    }

    pub fn error_limit(&self) -> usize {
        self.error_limit.load(Ordering::Relaxed)
    }

    /// GNU ld carries on with the first definition after a duplicate,
    /// even for -r. Only LLD defers a missing --defsym target long enough
    /// to write a dependency rule. Classify before limiting diagnostics.
    #[cold]
    pub fn definition_errors(&self, errors: Vec<ResolveError>, lld: bool) -> String {
        let late = if lld { ResolveErrorKind::UndefinedAlias } else { ResolveErrorKind::Duplicate };
        if errors.iter().all(|e| e.kind == late) {
            self.set_error_dependencies(true);
        }
        let messages = self.apply_error_limit(errors.into_iter().map(|error| error.message).collect());
        messages.join(error_separator(lld))
    }

    /// Both linkers emit the rule for an ordinary unresolved reference.
    /// GNU ld aborts earlier on a non-default visibility.
    #[cold]
    pub fn undefined_errors(&self, errors: Vec<ResolveError>, lld: bool) -> String {
        if lld || errors.iter().all(|e| e.kind != ResolveErrorKind::UndefinedNonDefault) {
            self.set_error_dependencies(true);
        }
        let messages = self.apply_error_limit(errors.into_iter().map(|error| error.message).collect());
        messages.join(error_separator(lld))
    }

    /// Trim a list of diagnostics to the configured limit, adding the line
    /// that says what was left out.
    pub fn apply_error_limit(&self, mut messages: Vec<String>) -> Vec<String> {
        let limit = self.error_limit();
        if limit == 0 || messages.len() <= limit {
            return messages;
        }
        let dropped = messages.len() - limit;
        messages.truncate(limit);
        messages.push(format!("too many errors emitted, stopping now (use --error-limit=0 to see all {dropped} more)"));
        messages
    }
}

/// What goes between the errors of one failure. LLD starts each with
/// `NAME: error: `, which the driver writes after a blank line.
#[cold]
fn error_separator(lld: bool) -> &'static str {
    if lld { "\n\n" } else { "\n" }
}

/// Which errors to finish before they are sorted and trimmed to `limit`, by
/// their first lines with the line break: those up to the returned one. The
/// first line alone sorts any other after `limit` of these. `None`: all.
#[cold]
pub fn last_shown<'a>(first_lines: impl Iterator<Item = &'a str>, limit: usize) -> Option<String> {
    let mut lines: Vec<&str> = first_lines.collect();
    // A symbol's name can hold a line break. Such a line can start another.
    if limit == 0 || lines.len() <= limit || lines.iter().any(|line| line.find('\n') != Some(line.len() - 1)) {
        return None;
    }
    Some((*lines.select_nth_unstable(limit - 1).1).to_owned())
}

/// Render a symbol using its frontend's GNU or LLVM demangling policy.
/// Names that do not parse, and names under `--no-demangle`, stay literal.
pub fn symbol_name(name: &[u8], demangle: bool, lld: bool) -> std::borrow::Cow<'_, str> {
    if demangle && let Some(text) = if lld { bald_demangle::llvm(name) } else { bald_demangle::gnu(name) } {
        return std::borrow::Cow::Owned(text);
    }
    // lld demangles the name before a version and prints the version after.
    if demangle
        && lld
        && let Some(at) = name.iter().position(|&byte| byte == b'@')
        && let Some(text) = bald_demangle::llvm(&name[..at])
    {
        return std::borrow::Cow::Owned(text + &String::from_utf8_lossy(&name[at..]));
    }
    String::from_utf8_lossy(name)
}

/// What a symbol-resolution error reports, for the policies that treat
/// some kinds as recoverable (`--noinhibit-exec`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum ResolveErrorKind {
    Other,
    /// A symbol defined more than once.
    Duplicate,
    /// A thread-local definition or reference meets a non-thread-local one.
    TlsMismatch,
    /// An unresolved hidden, internal or protected reference.
    UndefinedNonDefault,
    /// An alias expression with an undefined or cyclic target.
    UndefinedAlias,
}

/// A symbol-resolution error. Errors order by message, so reports are
/// stable however shards produced them.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ResolveError {
    pub message: String,
    pub kind: ResolveErrorKind,
}
impl ResolveError {
    pub fn new(kind: ResolveErrorKind, message: String) -> Self {
        Self { message, kind }
    }
    pub fn other(message: String) -> Self {
        Self::new(ResolveErrorKind::Other, message)
    }
    pub fn undefined_alias(message: String) -> Self {
        Self::new(ResolveErrorKind::UndefinedAlias, message)
    }
}

/// A duplicate has already retained its first definition; only severity varies.
#[cold]
pub fn report_duplicate(warnings: Option<&Diagnostics>, errors: &mut Vec<ResolveError>, message: String, lld: bool) {
    if let Some(diagnostics) = warnings {
        if lld {
            diagnostics.warn(format_args!("{message}"));
        } else {
            diagnostics.recovered_error(format_args!("{message}"));
        }
    } else {
        errors.push(ResolveError::new(ResolveErrorKind::Duplicate, message));
    }
}

// Stored only inside the existing private warning envelope, never a disk path.
const RECOVERED_ERROR: &str = "\0bald-recovered-error\0";
const BFD_WARNING: &str = "\0bald-bfd-warning\0";
const PRINTED: &str = "\0bald-printed\0";

#[cfg(test)]
mod tests {
    use super::{ColorMode, Diagnostics, last_shown};

    #[test]
    fn errors_past_the_limit_need_only_their_first_line() {
        let mut seed = 1u64;
        let mut next = |below: u64| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 33) % below
        };
        for round in 0..2000 {
            // Names that are equal, start one another, or hold a byte that sorts before a line break.
            let names = if round % 4 == 0 { ["a", "a\n>", "a\n", "b"] } else { ["a", "ab", "a\t", "b"] };
            let errors: Vec<(String, String)> =
                (0..next(9)).map(|_| (format!("{}\n", names[next(4) as usize]), format!(">>> {}", next(5)))).collect();
            let limit = next(5) as usize;
            let last = last_shown(errors.iter().map(|(line, _)| line.as_str()), limit);
            let mut whole: Vec<String> = errors.iter().map(|(line, rest)| format!("{line}{rest}")).collect();
            let shown = |line: &String| last.as_ref().is_none_or(|last| line <= last);
            let mut trimmed: Vec<String> = errors
                .iter()
                .map(|(line, rest)| if shown(line) { format!("{line}{rest}") } else { line.clone() })
                .collect();
            whole.sort();
            trimmed.sort();
            let kept = if limit == 0 { errors.len() } else { limit.min(errors.len()) };
            assert_eq!(whole[..kept], trimmed[..kept], "{errors:?} {limit}");
        }
    }

    #[test]
    fn a_link_asks_the_terminal_once_and_only_for_automatic_color() {
        for (mode, fixed) in [(ColorMode::Never, false), (ColorMode::Always, true)] {
            let diagnostics = Diagnostics::default();
            diagnostics.set_color(mode);
            assert_eq!(diagnostics.resolve_color(|| unreachable!()), fixed);
        }
        for terminal in [false, true] {
            let diagnostics = Diagnostics::default();
            for sample in [terminal, !terminal] {
                diagnostics.set_color(ColorMode::Auto);
                assert_eq!(diagnostics.resolve_color(|| sample), sample);
                assert_eq!(diagnostics.resolve_color(|| unreachable!()), sample);
            }
        }
    }
}
