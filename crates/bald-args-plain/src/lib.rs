//! The options of an ordinary static link: its inputs and how they are
//! searched, its output and entry, and the sections it keeps.
pub mod link_mode;

use bald_args_brackets::Bracket;
use bald_args_common::InputKind;
use bald_args_macho::MachoArgs;
use bald_args_state::{
    CommonState, ElfDynamicState, ElfLayoutState, ElfLinkState, InputState, SavedInputState, operand::Operand,
    scope::ScopeOption,
};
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
    if select_sections(layout, arg) {
        return Ok(Step::Handled);
    }
    if matches!(arg, "-u" | "--undefined") {
        let Some(name) = argv.next() else {
            return Err(Refusal::Missing(if arg == "-u" { "-u" } else { "--undefined" }));
        };
        dynamic.args.undefined.push(name.into());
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

/// Section garbage collection and the unwind table's search index.
fn select_sections(layout: &mut ElfLayoutState, arg: &str) -> bool {
    match arg {
        "--gc-sections" => layout.args.gc_sections = true,
        "--no-gc-sections" => layout.args.gc_sections = false,
        "--eh-frame-hdr" | "--no-eh-frame-hdr" => {
            layout.args.eh_frame_hdr = arg == "--eh-frame-hdr";
            layout.eh_frame_hdr_explicit = true;
        }
        _ => return false,
    }
    true
}
