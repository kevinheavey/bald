//! The start of a command line for the driver that follows GNU ld, up to the
//! first word that only the parser's other handlers know. A compiler's whole
//! command usually consists of these words, and then no other handler runs.
use crate::{Grammar, Step, step};
use bald_args_macho::MachoArgs;
use bald_args_state::{
    CommonState, ElfDynamicState, ElfLayoutState, ElfLinkState, InputState, ParseState, SavedInputState,
};
use bald_args_z_switches::Switch;
use bald_elf_types::Arch;

/// Split an option from a value in the same word.
fn joined(arg: &str) -> Option<(&'static str, &str)> {
    if let Some(value) = arg.strip_prefix("-L") {
        return if value.is_empty() { None } else { Some(("-L", value)) };
    }
    if let Some(value) = arg.strip_prefix("-l") {
        // The other handlers read these as long names, unlike GNU ld.
        let long = value.starts_with("ibrary") || value.starts_with("to-O") || value.starts_with("arge-address-aware");
        return if value.is_empty() || long { None } else { Some(("-l", value)) };
    }
    if let Some(value) = arg.strip_prefix("--output=") {
        return Some(("--output", value));
    }
    if let Some(value) = arg.strip_prefix("--library=") {
        return Some(("--library", value));
    }
    if let Some(value) = arg.strip_prefix("--library-path=") {
        return Some(("--library-path", value));
    }
    if let Some(value) = arg.strip_prefix("--entry=") {
        return Some(("--entry", value));
    }
    if let Some(value) = arg.strip_prefix("--undefined=") {
        return Some(("--undefined", value));
    }
    None
}

/// The one word that an option may take as its value.
struct Value<'arg> {
    value: Option<&'arg str>,
}

impl<'arg> Iterator for Value<'arg> {
    type Item = &'arg str;

    fn next(&mut self) -> Option<&'arg str> {
        self.value.take()
    }
}

/// The levels of `-O` that keep the default, to merge equal constants.
fn level(arg: &str) -> Option<u8> {
    match arg {
        "-O1" => Some(1),
        "-O2" => Some(2),
        "-O3" => Some(3),
        _ => None,
    }
}

/// Read one word, and the next if it is a value. The result is how many were
/// read: none if another handler has to read them.
#[expect(clippy::too_many_arguments, reason = "the parts of the parser state that these options change")]
fn word<'arg>(
    arg: &'arg str,
    next: Option<&'arg str>,
    input: &mut InputState<'arg>,
    stack: &mut Vec<SavedInputState>,
    common: &mut CommonState<'arg>,
    layout: &mut ElfLayoutState,
    link: &mut ElfLinkState,
    dynamic: &mut ElfDynamicState,
    macho: &mut MachoArgs,
    emulation: &mut Option<Arch>,
) -> usize {
    if arg == "-" || !arg.starts_with('-') {
        input.push_file(arg);
        return 1;
    }
    if arg == "-z" {
        let Some(keyword) = next else { return 0 };
        return match Switch::parse(keyword, false) {
            // `-z text` also changes how relocations in read-only sections are reported.
            None | Some((Switch::PureText, _)) => 0,
            Some((switch, on)) => {
                switch.set(&mut link.z, on);
                2
            }
        };
    }
    if arg == "-m" {
        let Some(name) = next else { return 0 };
        if name != "elf_x86_64" {
            return 0;
        }
        *emulation = Some(Arch::X86_64);
        return 2;
    }
    if let Some(level) = level(arg) {
        macho.optimize = level;
        return 1;
    }
    // GCC names its plugin in every link. Only inputs for LTO use it.
    if arg == "-plugin" {
        let Some(path) = next else { return 0 };
        if common.mode.lld() {
            return 0;
        }
        link.set_plugin(path.into(), false);
        return 2;
    }
    if let Some(option) = arg.strip_prefix("-plugin-opt=") {
        if common.mode.lld() {
            return 0;
        }
        link.args.plugin_opts.push(option.into());
        return 1;
    }
    // GNU ld completes this to --dll-verbose.
    if arg == "--dll" {
        return 0;
    }
    if let Some((option, value)) = joined(arg) {
        let value = Value { value: Some(value) };
        let (handled, _) = plain(option, value, input, stack, common, layout, link, dynamic, macho);
        return if handled { 1 } else { 0 };
    }
    let (handled, left) = plain(arg, Value { value: next }, input, stack, common, layout, link, dynamic, macho);
    if !handled {
        0
    } else if next.is_some() && left.value.is_none() {
        2
    } else {
        1
    }
}

/// Whether `step` knows the option, and the words after it that are left.
#[expect(clippy::too_many_arguments, reason = "the parts of the parser state that these options change")]
fn plain<'arg, I: Iterator<Item = &'arg str>>(
    arg: &'arg str,
    mut argv: I,
    input: &mut InputState<'arg>,
    stack: &mut Vec<SavedInputState>,
    common: &mut CommonState<'arg>,
    layout: &mut ElfLayoutState,
    link: &mut ElfLinkState,
    dynamic: &mut ElfDynamicState,
    macho: &mut MachoArgs,
) -> (bool, I) {
    let grammar = Grammar { llvm: false, gnu_pe: false };
    let result = step(&grammar, arg, &mut argv, input, stack, common, layout, link, dynamic, macho);
    (matches!(result, Ok(Step::Handled)), argv)
}

/// The words by position. The proofs need a type that hides the slice.
trait Line<'arg> {
    fn word(&self, at: usize) -> Option<&'arg str>;
}

struct Words<'words, 'arg> {
    words: &'words [&'arg str],
}

impl<'arg> Line<'arg> for Words<'_, 'arg> {
    fn word(&self, at: usize) -> Option<&'arg str> {
        if at < self.words.len() { Some(self.words[at]) } else { None }
    }
}

#[expect(clippy::too_many_arguments, reason = "the parts of the parser state that these options change")]
fn read_line<'arg, L: Line<'arg>>(
    line: &L,
    input: &mut InputState<'arg>,
    stack: &mut Vec<SavedInputState>,
    common: &mut CommonState<'arg>,
    layout: &mut ElfLayoutState,
    link: &mut ElfLinkState,
    dynamic: &mut ElfDynamicState,
    macho: &mut MachoArgs,
    emulation: &mut Option<Arch>,
) -> usize {
    let mut done = 0;
    while let Some(arg) = line.word(done) {
        let next = line.word(done + 1);
        let taken = word(arg, next, input, stack, common, layout, link, dynamic, macho, emulation);
        if taken == 0 {
            break;
        }
        done += taken;
    }
    done
}

/// `read` for the state of a parser. It leaves words that are not UTF-8 to the other handlers.
pub fn front<'arg>(words: &[&'arg str], state: &mut ParseState<'arg>) -> usize {
    if state.input.native_argv.active() {
        return 0;
    }
    read(
        words,
        &mut state.input,
        &mut state.input_stack,
        &mut state.common,
        &mut state.elf_layout,
        &mut state.elf_link,
        &mut state.elf_dynamic,
        &mut state.macho,
        &mut state.optimization.args.emulation,
    )
}

/// Read words from the front, and count those that are done. Words that are
/// wrong stay too, so that the other handlers report them.
#[expect(clippy::too_many_arguments, reason = "the parts of the parser state that these options change")]
fn read<'arg>(
    words: &[&'arg str],
    input: &mut InputState<'arg>,
    stack: &mut Vec<SavedInputState>,
    common: &mut CommonState<'arg>,
    layout: &mut ElfLayoutState,
    link: &mut ElfLinkState,
    dynamic: &mut ElfDynamicState,
    macho: &mut MachoArgs,
    emulation: &mut Option<Arch>,
) -> usize {
    read_line(&Words { words }, input, stack, common, layout, link, dynamic, macho, emulation)
}
