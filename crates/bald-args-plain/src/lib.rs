//! The options of an ordinary static link: its inputs and how they are
//! searched, its output and entry, and the sections and symbols it keeps.
pub mod finish;
mod letters;
pub mod link_mode;
pub mod settle;
pub mod words;

use bald_args_brackets::Bracket;
use bald_args_build_id::Request as BuildId;
use bald_args_common::{InputKind, Temporaries};
use bald_args_macho::MachoArgs;
use bald_args_state::{
    CommonState, ElfDynamicState, ElfLayoutState, ElfLinkState, InputState, OptimizationState, SavedInputState,
    operand::Operand, scope::ScopeOption,
};
use bald_args_tables::{named::Named, settings::Setting};
use bald_args_threads::Request;
use link_mode::Route;

/// Why a recognized option is refused.
pub enum Refusal {
    /// The named option ends the command line without its operand.
    Missing(&'static str),
    /// A message that starts with the option's own spelling.
    Named(&'static str),
    Plain(&'static str),
    Native(String),
}

impl From<&'static str> for Refusal {
    fn from(message: &'static str) -> Self {
        Self::Plain(message)
    }
}

/// What remains to do after an option was recognized.
pub enum Step<'arg> {
    Unrecognized,
    Handled,
    /// The number of threads, which no part of the output depends on.
    Threads(Request<'arg>),
}

pub struct Grammar {
    pub llvm: bool,
    pub gnu_pe: bool,
}

/// Read one option, and the word after it if that is its operand.
#[expect(clippy::too_many_arguments, reason = "the parts of the parser state that these options change")]
pub fn step<'arg>(
    grammar: &Grammar,
    arg: &str,
    argv: &mut impl Iterator<Item = &'arg str>,
    input: &mut InputState<'arg>,
    stack: &mut Vec<SavedInputState>,
    common: &mut CommonState<'arg>,
    layout: &mut ElfLayoutState,
    link: &mut ElfLinkState,
    dynamic: &mut ElfDynamicState,
    macho: &mut MachoArgs,
    optimization: &mut OptimizationState,
) -> Result<Step<'arg>, Refusal> {
    if let Some(option) = ScopeOption::parse(arg) {
        return match input.change_scope(stack, option) {
            Ok(()) => Ok(Step::Handled),
            Err(error) => Err(match option {
                ScopeOption::Bracket(Bracket::StartGroup | Bracket::EndGroup) => Refusal::Named(error),
                ScopeOption::Push
                | ScopeOption::Pop
                | ScopeOption::AsNeeded(_)
                | ScopeOption::WholeArchive(_)
                | ScopeOption::Bracket(Bracket::StartLib | Bracket::EndLib) => Refusal::Plain(error),
            }),
        };
    }
    if select_sections(layout, arg) || leave_out(common, link, arg, macho.ld64_syntax) {
        return Ok(Step::Handled);
    }
    if matches!(arg, "-u" | "--undefined") {
        let Some(name) = argv.next() else {
            return Err(Refusal::Missing(if arg == "-u" { "-u" } else { "--undefined" }));
        };
        dynamic.args.undefined.push(name.into());
        return Ok(Step::Handled);
    }
    if matches!(arg, "-dynamic-linker" | "--dynamic-linker") {
        let Some(path) = argv.next() else {
            let single = arg == "-dynamic-linker";
            return Err(Refusal::Missing(if single { "-dynamic-linker" } else { "--dynamic-linker" }));
        };
        layout.args.dynamic_linker = path.into();
        layout.args.dynamic_linker_given = true;
        layout.args.dynamic_linker_long = true;
        return Ok(Step::Handled);
    }
    // GNU ld's short name of it does not lift a leading `-static`.
    if arg == "-I" {
        let Some(path) = argv.next() else { return Err(Refusal::Missing("-I")) };
        layout.args.dynamic_linker = path.into();
        layout.args.dynamic_linker_given = true;
        return Ok(Step::Handled);
    }
    if let Some(setting) = Setting::parse(arg) {
        setting.set(input, common, layout, link, dynamic, optimization);
        return Ok(Step::Handled);
    }
    if let Some(named) = Named::parse(arg) {
        let Some(name) = argv.next() else { return Err(Refusal::Missing(named.spelling())) };
        named.set(name, common, layout, link, dynamic);
        return Ok(Step::Handled);
    }
    let ld64 = macho.ld64_syntax;
    let platform = macho.output_option.is_some();
    match link_mode::route(&mut common.mode, arg, argv, grammar.llvm, ld64, platform) {
        None => return Ok(Step::Unrecognized),
        Some(Route::Switch(mode, result)) => {
            link_mode::apply(grammar.gnu_pe, input, common, layout, link, macho, mode, result)?;
        }
        Some(Route::Value(Operand::Missing(flag))) => return Err(Refusal::Missing(flag)),
        Some(Route::Value(Operand::Output { path, explicit })) => {
            common.args.output = input.native_argv.output(path).map_err(Refusal::Native)?;
            common.args.output_explicit = explicit;
        }
        Some(Route::Value(Operand::Entry(symbol))) => {
            if symbol.is_empty() && ld64 {
                return Err(Refusal::Plain("undefined entry symbol: empty -e"));
            }
            common.args.entry.set_cli(symbol, common.mode.lld());
        }
        Some(Route::Value(Operand::Directory(dir))) => {
            let dir = input.native_argv.output(dir).map_err(Refusal::Native)?;
            input.lib_dirs.push(dir);
        }
        Some(Route::Value(Operand::Library(name))) => input.push(InputKind::Lib(name.into())),
        Some(Route::Value(Operand::Threads(value))) => return Ok(Step::Threads(Request::Count(value))),
    }
    Ok(Step::Handled)
}

/// Section garbage collection, the unwind table's search index, and the build ID.
fn select_sections(layout: &mut ElfLayoutState, arg: &str) -> bool {
    match arg {
        "--gc-sections" => layout.args.gc_sections = true,
        "--no-gc-sections" => layout.args.gc_sections = false,
        "--eh-frame-hdr" | "--no-eh-frame-hdr" => {
            layout.args.eh_frame_hdr = arg == "--eh-frame-hdr";
            layout.eh_frame_hdr_explicit = true;
        }
        // Both GNU ld and the pinned LLD 23 reference default to SHA-1.
        "--build-id" => layout.build_id.apply(BuildId::DefaultStyle, false),
        "--no-build-id" => layout.build_id.apply(BuildId::Disable, false),
        _ => return false,
    }
    true
}

/// Which debug sections and symbols to leave out. GNU ld and lld keep one strip
/// mode and one discard mode, so a later option undoes an earlier one.
fn leave_out(common: &mut CommonState<'_>, link: &mut ElfLinkState, arg: &str, ld64: bool) -> bool {
    match arg {
        // ld64 ignores its obsolete -s with a warning, which its own handler gives.
        "-s" if ld64 => return false,
        "-s" | "--strip-all" => {
            common.args.strip_all = true;
            bald_args_values::retain_mode::<false>(common, link);
        }
        "-S" | "--strip-debug" => {
            common.args.strip_debug = true;
            bald_args_values::retain_mode::<false>(common, link);
            common.args.strip_all &= ld64;
        }
        // Either undoes an earlier -x. ld64's -X does nothing.
        "-X" | "--discard-locals" | "-discard-locals" => {
            common.args.temporaries = Temporaries::None;
            common.args.discard_locals &= ld64;
        }
        "--discard-none" => {
            common.args.temporaries = Temporaries::All;
            common.args.discard_locals = false;
        }
        // -x keeps static globals, discards ordinary locals; every backend reads it once the format is known.
        "-x" | "--discard-all" | "-discard-all" => common.args.discard_locals = true,
        _ => return false,
    }
    true
}
