use bald_elf_estimate::{InputEstimate, PrimedSizes};
use bald_error_core::ErrorKind;
use bald_input_format::InputFormat;
use bald_pool_policy::AutomaticRoute;
use std::num::NonZeroU8;
use std::path::Path;

/// A failed link: the error to report and the status to exit with.
pub struct CliFailure {
    error: bald_error_core::Error,
    exit_code: NonZeroU8,
    color: Option<bool>,
    /// A line printed after the error, once.
    note: Option<&'static str>,
    /// Whether the report gives the error's category, as `error[category]:`.
    tagged: bool,
}

impl CliFailure {
    pub fn new(error: bald_error_core::Error) -> Self {
        Self { error, exit_code: NonZeroU8::MIN, color: None, note: None, tagged: true }
    }

    pub fn categorized(kind: ErrorKind, error: impl Into<anyhow::Error>) -> Self {
        Self::new(bald_error::categorize(kind, error))
    }

    pub fn with_exit_code(self, exit_code: NonZeroU8) -> Self {
        Self { exit_code, ..self }
    }

    pub fn into_error(self) -> bald_error_core::Error {
        self.error
    }

    pub fn error(&self) -> &bald_error_core::Error {
        &self.error
    }

    pub fn exit_code(&self) -> NonZeroU8 {
        self.exit_code
    }

    pub fn with_color(self, color: bool) -> Self {
        Self { color: Some(color), ..self }
    }

    /// Keep a detected frontend's policy when the caller supplied a fallback.
    /// A command line for one of LLD's drivers reports a plain `error:`, as
    /// LLD does: build tools and tests search for it (MSBuild takes no line
    /// that has `error[` for an error).
    pub fn with_frontend(self, color: bool, lld: bool) -> Self {
        Self { color: self.color.or(Some(color)), tagged: !lld, ..self }
    }

    pub fn with_note(self, note: &'static str) -> Self {
        Self { note: Some(note), ..self }
    }

    /// Print the error to stderr, as the command line reports it.
    pub fn report(&self, outcome: Option<&Path>) {
        self.report_as("bald", outcome);
    }

    /// Print each error of the failure (a blank line separates them) as a
    /// line starting `NAME: error: `; false if this process does not print.
    #[cold]
    fn report_untagged(&self, name: &str, color: bool, outcome: Option<&Path>) -> bool {
        use std::io::Write as _;
        if outcome.is_some() || bald_error::already_reported(&self.error) {
            return false;
        }
        let bytes = bald_error::display_bytes(&self.error).unwrap_or_else(|| format!("{:#}", self.error).into_bytes());
        let bytes = bald_input_file_name::restore(&bytes);
        let head = if color { "\x1b[1;31merror:\x1b[0m" } else { "error:" };
        let mut stderr = std::io::stderr().lock();
        let mut rest: &[u8] = &bytes;
        while !rest.is_empty() {
            let end = rest.windows(2).position(|pair| pair == b"\n\n").map_or(rest.len(), |at| at + 2);
            // Like LLD, leave a blank line only after an error of several lines.
            let error = &rest[..end];
            let one_line = error.strip_suffix(b"\n\n").is_some_and(|error| !error.contains(&b'\n'));
            let _ = write!(stderr, "{name}: {head} ");
            let _ = stderr.write_all(&error[..end - usize::from(one_line)]);
            rest = &rest[end..];
        }
        if !bytes.is_empty() {
            let _ = writeln!(stderr);
        }
        true
    }

    /// Print a cold CLI failure under the selected frontend's name, or write it
    /// to the `outcome` of a process started for one request.
    pub fn report_as(&self, name: &str, outcome: Option<&Path>) {
        let color = self.color.unwrap_or(false);
        if self.tagged || !self.report_untagged(name, color, outcome) {
            bald_error::report_as(name, color, &self.error, outcome);
        }
        if let Some(note) = self.note {
            if color {
                eprintln!("{name}: \x1b[1;36mnote:\x1b[0m {note}");
            } else {
                eprintln!("{name}: note: {note}");
            }
        }
    }
}

impl From<bald_error_core::Error> for CliFailure {
    fn from(error: bald_error_core::Error) -> Self {
        Self::new(error)
    }
}

/// The process a link runs in.
#[derive(Clone, Copy)]
pub struct Invocation<'program> {
    one_shot: bool,
    maximum: Option<std::num::NonZeroUsize>,
    start: std::time::Instant,
    program: Option<&'program std::ffi::OsStr>,
    target: Option<InputFormat>,
    outcome: Option<&'program Path>,
}

impl<'program> Invocation<'program> {
    /// Supply the original executable name retained by the argument loader.
    pub fn with_program(self, program: Option<&'program std::ffi::OsStr>) -> Self {
        Self { program, ..self }
    }

    pub fn program(self) -> Option<&'program std::ffi::OsStr> {
        self.program
    }

    pub fn with_max_threads(self, maximum: Option<std::num::NonZeroUsize>) -> Self {
        Self { maximum, ..self }
    }

    pub fn max_threads(self) -> Option<std::num::NonZeroUsize> {
        self.maximum
    }

    pub fn with_target(self, target: Option<bald_env::isolated::Target>) -> Self {
        use bald_env::isolated::Target;
        let target = target.map(|format| match format {
            Target::Elf => InputFormat::Elf,
            Target::Macho => InputFormat::Macho,
            Target::Coff => InputFormat::Coff,
            Target::Wasm => InputFormat::Wasm,
        });
        Self { target, ..self }
    }

    pub fn target(self) -> Option<InputFormat> {
        self.target
    }

    /// Where a process started for one request reports ([`bald_env::isolated`]).
    pub fn with_outcome(self, outcome: Option<&'program Path>) -> Self {
        Self { outcome, ..self }
    }

    pub fn outcome(self) -> Option<&'program Path> {
        self.outcome
    }

    pub fn is_one_shot(self) -> bool {
        self.one_shot
    }

    pub fn start(self) -> std::time::Instant {
        self.start
    }

    /// The `bald` executable, whose process exists for this one link
    /// (started at `start`): it may fork (`--fork`), set process-wide memory
    /// and CPU placement policy, leave its storage and worker pools to
    /// process exit, and end with a quick exit (`Completion`).
    pub fn one_shot_process(start: std::time::Instant) -> Self {
        Self { one_shot: true, maximum: None, start, program: None, target: None, outcome: None }
    }

    /// One of any number of links in this process, concurrent or in turn:
    /// it never forks (`--fork` is ignored), sets no process-wide policy,
    /// and releases link-owned resources before returning. LLVM runtime images
    /// and their immutable backend-option registries may remain process-owned.
    pub fn embedded() -> Self {
        Self {
            one_shot: false,
            maximum: None,
            start: std::time::Instant::now(),
            program: None,
            target: None,
            outcome: None,
        }
    }
}

/// Invoke a native frontend with the limits and program name of a library call.
#[inline]
pub fn link_embedded(
    argv: &[&str],
    program: &std::ffi::OsStr,
    maximum: Option<std::num::NonZeroUsize>,
    link: impl FnOnce(&[&str], Invocation<'_>) -> Result<Completion, CliFailure>,
) -> bald_error_core::Result<()> {
    let invocation = Invocation::embedded().with_program(Some(program)).with_max_threads(maximum);
    link(argv, invocation).map(|_| ()).map_err(CliFailure::into_error)
}

/// What a successful link leaves to its process.
#[derive(Default)]
pub struct Completion {
    #[cfg(target_os = "linux")]
    pub quick_exit: Option<QuickExit>,
}

/// A one-shot `--quick-exit` link: its storage, its worker count, and the
/// read-only input ranges to discard with the arenas at exit.
pub type QuickExit = (bald_input_storage::LinkStorage, usize, Vec<(usize, usize)>);

/// Invocation-level values used by worker-sizing decisions.
#[derive(Clone, Copy)]
pub struct LinkRuntime<'a> {
    pub workers: bald_env::WorkerConfig,
    pub riscv64: bool,
    /// Input sizes the invocation priced up front, if it did.
    pub primed_sizes: Option<&'a PrimedSizes<'a>>,
}

/// Decisions made before a format driver takes ownership of execution.
#[derive(Clone, Copy)]
pub struct LinkExecution<'a> {
    pub runtime: LinkRuntime<'a>,
    pub layout_tuning: bald_layout_options::Tuning,
    pub defer_pool: bool,
    pub input_estimate: Option<InputEstimate>,
    pub automatic_route: Option<AutomaticRoute>,
    /// The [`Invocation::outcome`], for a plugin that ends the process.
    pub outcome: Option<&'a Path>,
}

/// Formats handled after the WebAssembly handoff.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NativeFormat {
    Elf,
    Macho,
    Coff,
}

impl NativeFormat {
    #[inline]
    pub fn from_input(format: InputFormat) -> Option<Self> {
        match format {
            InputFormat::Elf => Some(Self::Elf),
            InputFormat::Macho => Some(Self::Macho),
            InputFormat::Coff => Some(Self::Coff),
            InputFormat::Wasm => None,
        }
    }
}

#[cfg(test)]
#[test]
fn native_formats_exclude_webassembly() {
    assert_eq!(NativeFormat::from_input(InputFormat::Elf), Some(NativeFormat::Elf));
    assert_eq!(NativeFormat::from_input(InputFormat::Macho), Some(NativeFormat::Macho));
    assert_eq!(NativeFormat::from_input(InputFormat::Coff), Some(NativeFormat::Coff));
    assert_eq!(NativeFormat::from_input(InputFormat::Wasm), None);
}

/// The capabilities a format frontend needs for one link.
pub struct LinkRequest<'arg, 'link, 'call> {
    /// The expanded arguments, if they are those of this process.
    pub command_line: Option<&'call [&'call str]>,
    pub input_context: &'call bald_input_load::InputContext<'link>,
    pub diagnostics: &'call bald_args_diagnostics::Diagnostics,
    pub output_transaction: &'call bald_output_io::OutputTransaction,
    pub args: bald_args_types::BackendArgs<'call, 'arg>,
    pub timer: &'call mut bald_timing::Timer,
    pub input_format: NativeFormat,
    pub pe_route: Option<bald_pool_policy::PeRoute>,
    pub execution: LinkExecution<'call>,
    pub cache_commit: bald_input_cache_state::CacheCommit<'link>,
}

/// A callable format frontend; the invocation runtime owns shared setup.
pub trait NativeBackend: Sync {
    fn link<'arg: 'link, 'link>(
        &self,
        par: &bald_par::Par,
        request: LinkRequest<'arg, 'link, '_>,
    ) -> bald_error_core::Result<()>;

    fn rejected_elf_inputs(
        &self,
        _par: &bald_par::Par,
        _inputs: bald_args_native::rejected::RejectedElfInputs<'_>,
        _diagnostics: &bald_args_diagnostics::Diagnostics,
        error: bald_error_core::Error,
    ) -> bald_error_core::Error {
        error
    }

    fn wasm(
        &self,
        _par: &bald_par::Par,
        _argv: &[&str],
        _invocation: Invocation,
        _probe: bool,
    ) -> Option<Result<Completion, CliFailure>> {
        None
    }

    fn wasm_help(&self, _invocation: Invocation) -> Option<&'static str> {
        None
    }
}

/// `--help` names the executable, says which formats it links and whose
/// options it takes besides the GNU ld options it lists.
pub fn help_for(text: String, target: Option<InputFormat>, name: Option<&str>) -> String {
    let Some(rest) = text.strip_prefix("bald — a fast ELF linker\n\nUSAGE: bald ") else {
        return text;
    };
    let (name, title) = match target {
        None => ("bald", "a fast linker for ELF, Mach-O, PE/COFF and WebAssembly"),
        Some(InputFormat::Elf) => (name.unwrap_or("bald-elf"), "a fast ELF linker"),
        Some(InputFormat::Macho) => ("bald-macho", "a fast Mach-O linker"),
        Some(InputFormat::Coff) => ("bald-pe", "a fast PE/COFF linker"),
        Some(InputFormat::Wasm) => ("bald-wasm", "a fast WebAssembly linker"),
    };
    let rest = rest.replace("/path/to/bald ", &format!("/path/to/{name} "));
    let rest = if target.is_none() {
        rest.replacen(
            "<input>...\n",
            "<input>...\n\nThe input format is detected automatically. Use ld64-style options for\nMach-O, lld-link-style options for PE/COFF, and wasm-ld-style options for\nWebAssembly.\n",
            1,
        )
    } else if target == Some(InputFormat::Elf) {
        rest.replace("(ld.bfd, ld.lld, ld64.lld, lld-link, wasm-ld)", "(ld.bfd, ld.lld)")
    } else {
        rest
    };
    format!("{name} — {title}\n\nUSAGE: {name} {rest}")
}

pub fn print_reply(
    text: String,
    target: Option<InputFormat>,
    wasm_help: Option<&str>,
    name: Option<&str>,
) -> Result<Completion, CliFailure> {
    let detailed = text.contains("\nOPTIONS:\n");
    let text = help_for(text, target, name);
    let mut stdout = std::io::stdout().lock();
    use std::io::Write as _;
    let mut write = || -> std::io::Result<()> {
        stdout.write_all(text.as_bytes())?;
        if detailed && let Some(help) = wasm_help {
            writeln!(stdout, "\nWebAssembly options:\n{help}")?;
        }
        Ok(())
    };
    write().map_err(|error| {
        CliFailure::categorized(
            ErrorKind::Environment,
            anyhow::Error::new(error).context("cannot write command output"),
        )
    })?;
    Ok(Completion::default())
}

/// The note a failed GNU-style link with ld.lld's options gives.
pub const LLD_HINT: &str = "this command line looks written for ld.lld; run bald through a \
                        symbolic link named ld.lld to follow ld.lld's rules";
