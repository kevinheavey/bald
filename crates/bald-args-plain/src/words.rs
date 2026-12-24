//! The start of a command line for the driver that follows GNU ld, up to the
//! first word that only the parser's other handlers know. A compiler's whole
//! command usually consists of these words, and then no other handler runs.
use crate::{Grammar, Step, step};
use bald_args_macho::MachoArgs;
use bald_args_state::{
    CommonState, ElfDynamicState, ElfLayoutState, ElfLinkState, FileRemap, InputState, OptimizationState, ParseState,
    SavedInputState,
};
use bald_args_tables::request::{Request, valued};
use bald_args_tables::{choice, keyword, machine};
use std::path::PathBuf;

/// Split an option from a value in the same word.
fn joined(arg: &str) -> Option<(&str, &str)> {
    if let Some(value) = arg.strip_prefix("-L") {
        return if value.is_empty() { None } else { Some(("-L", value)) };
    }
    if let Some(value) = arg.strip_prefix("-l") {
        // The other handlers read these as long names, unlike GNU ld.
        let long = value.starts_with("ibrary") || value.starts_with("to-O") || value.starts_with("arge-address-aware");
        return if value.is_empty() || long { None } else { Some(("-l", value)) };
    }
    let (name, value) = arg.split_once('=')?;
    if attached(name) { Some((name, value)) } else { None }
}

/// The long options that take a value after `=`.
fn attached(name: &str) -> bool {
    matches!(
        name,
        "--output"
            | "--library"
            | "--library-path"
            | "--entry"
            | "--undefined"
            | "--rpath"
            | "-rpath"
            | "--rpath-link"
            | "-rpath-link"
            | "--init"
            | "-init"
            | "--fini"
            | "-fini"
            | "--audit"
            | "--depaudit"
            | "--filter"
            | "--auxiliary"
            | "--sysroot"
            | "--ignore-unresolved-symbol"
            | "--require-defined"
            | "--keep-unique"
            | "--wrap"
            | "--soname"
            | "-soname"
            | "--dependency-file"
            | "--architecture"
            | "-Map"
            | "--Map"
    )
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
    optimization: &mut OptimizationState,
) -> usize {
    if arg == "-" || !arg.starts_with('-') {
        input.push_file(arg);
        return 1;
    }
    if arg == "-z" {
        let Some(word) = next else { return 0 };
        // `-z text` also replaces an earlier `--warn-textrel`, which is not one of these words.
        return if keyword::set(word, link) { 2 } else { 0 };
    }
    if arg == "-m" {
        let Some(name) = next else { return 0 };
        return if machine::set(name, common, optimization) { 2 } else { 0 };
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
    let chosen = choose(arg, next, input, common, layout, link);
    if chosen > 0 {
        return chosen;
    }
    let asked = ask(arg, next, input, common, layout, link, dynamic, optimization);
    if asked > 0 {
        return asked;
    }
    if let Some((option, value)) = joined(arg) {
        if empty_soname(option, Some(value)) {
            return 0;
        }
        let value = Value { value: Some(value) };
        let (handled, _) = plain(option, value, input, stack, common, layout, link, dynamic, macho, optimization);
        return if handled { 1 } else { 0 };
    }
    if empty_soname(arg, next) {
        return 0;
    }
    let (handled, left) =
        plain(arg, Value { value: next }, input, stack, common, layout, link, dynamic, macho, optimization);
    if !handled {
        0
    } else if next.is_some() && left.value.is_none() {
        2
    } else {
        1
    }
}

/// How many words an option with one of a few values takes, if this is one.
fn choose(
    arg: &str,
    next: Option<&str>,
    input: &mut InputState<'_>,
    common: &mut CommonState<'_>,
    layout: &mut ElfLayoutState,
    link: &mut ElfLinkState,
) -> usize {
    match (arg.split_once('='), next) {
        (Some((option, value)), _) => {
            if choice::set(option, value, input, common, layout, link) {
                1
            } else {
                0
            }
        }
        // These only take a value in the same word.
        (None, Some(value)) if !matches!(arg, "--build-id" | "--icf") => {
            if choice::set(arg, value, input, common, layout, link) { 2 } else { 0 }
        }
        (None, _) => 0,
    }
}

/// How many words an option about warnings or exports takes, or one that only
/// tunes the linker, if this is one.
#[expect(clippy::too_many_arguments, reason = "the parts of the parser state that these options change")]
fn ask(
    arg: &str,
    next: Option<&str>,
    input: &mut InputState<'_>,
    common: &mut CommonState<'_>,
    layout: &mut ElfLayoutState,
    link: &mut ElfLinkState,
    dynamic: &mut ElfDynamicState,
    optimization: &mut OptimizationState,
) -> usize {
    if common.mode.lld() {
        return 0;
    }
    if let Some(request) = Request::parse(arg) {
        request.set(input, common, layout, link, dynamic, optimization);
        return 1;
    }
    match (arg.split_once('='), next) {
        (Some((option, value)), _) => {
            if valued(option, value, input, dynamic) {
                1
            } else {
                0
            }
        }
        (None, Some(value)) => {
            if valued(arg, value, input, dynamic) {
                2
            } else {
                0
            }
        }
        (None, None) => 0,
    }
}

/// GNU ld warns about it, which needs the other handlers.
fn empty_soname(option: &str, value: Option<&str>) -> bool {
    let Some(value) = value else { return false };
    value.is_empty() && matches!(option, "-soname" | "--soname" | "-h")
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
    optimization: &mut OptimizationState,
) -> (bool, I) {
    let grammar = Grammar { llvm: false, gnu_pe: false };
    let result = step(&grammar, arg, &mut argv, input, stack, common, layout, link, dynamic, macho, optimization);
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
    optimization: &mut OptimizationState,
) -> usize {
    let mut done = 0;
    while let Some(arg) = line.word(done) {
        let next = line.word(done + 1);
        let taken = word(arg, next, input, stack, common, layout, link, dynamic, macho, optimization);
        if taken == 0 {
            break;
        }
        done += taken;
    }
    done
}

/// What a parser is told before it reads its first word.
pub struct Before {
    pub incremental: Option<bool>,
    pub chroot: Option<PathBuf>,
    pub file_remap: Option<FileRemap>,
    pub native_argv: bald_native_argv::Parse,
    pub lib_dirs: Vec<PathBuf>,
    pub lld: bool,
    /// The words are the options of GNU ld.
    pub gnu: bool,
}

/// Prepare a new state, and read the start of the line if it is GNU ld's. This counts the words that are done.
#[inline]
pub fn start<'arg>(state: &mut ParseState<'arg>, before: Before, words: &[&'arg str]) -> usize {
    // BALD_INCREMENTAL precedes command-line switches, including /INCREMENTAL[:NO].
    state.elf_link.args.incremental = matches!(before.incremental, Some(true));
    state.elf_link.args.incremental_requested = before.incremental.is_some();
    state.common.args.chroot = before.chroot;
    state.script.file_remap = before.file_remap;
    state.input.native_argv = before.native_argv;
    state.set_lld(before.lld, before.lib_dirs);
    // A compiler's line for GNU ld needs no other handler.
    if before.gnu { front(words, state) } else { 0 }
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
        &mut state.optimization,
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
    optimization: &mut OptimizationState,
) -> usize {
    read_line(&Words { words }, input, stack, common, layout, link, dynamic, macho, optimization)
}
