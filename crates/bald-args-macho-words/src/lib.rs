//! The start of an ld64 command line, up to the first word that only the
//! parser's other handlers know. A compiler's whole command usually consists
//! of these words, and then no other handler runs.
use anyhow::Result;
use bald_args_common::InputKind;
use bald_args_diagnostics::Diagnostics;
use bald_args_macho::MachoArgs;
use bald_args_macho_settings::{library, lists, setting};
use bald_args_parse_macho::dylib_versions::DylibVersions;
use bald_args_state::{CommonState, ElfDynamicState, ElfLinkState, InputState, ParseState};
use bald_args_threads::{Grammar, Request};
use bald_args_values::required_value;
use std::path::PathBuf;

/// The words from `at` on. Generic so that the proofs, which can't have a slice of strings, include it.
#[derive(Clone, Copy)]
struct Rest<'words, T> {
    words: &'words [T],
    at: usize,
}

impl<T: Copy> Iterator for Rest<'_, T> {
    type Item = T;

    fn next(&mut self) -> Option<T> {
        if self.at < self.words.len() {
            let word = self.words[self.at];
            self.at += 1;
            Some(word)
        } else {
            None
        }
    }
}

/// How many words an iterator has gone past.
trait Place {
    fn place(&self) -> usize;
}

impl<T> Place for Rest<'_, T> {
    fn place(&self) -> usize {
        self.at
    }
}

/// Options that other formats have too, as ld64 reads them.
#[expect(clippy::too_many_arguments, reason = "the parts of the parser state that these options change")]
fn shared<'arg, I: Iterator<Item = &'arg str>>(
    arg: &'arg str,
    argv: &mut I,
    diagnostics: &Diagnostics,
    input: &mut InputState<'arg>,
    common: &mut CommonState<'arg>,
    link: &mut ElfLinkState,
    dynamic: &mut ElfDynamicState,
    macho: &mut MachoArgs,
) -> Result<bool> {
    match arg {
        "-o" => {
            let path = required_value(argv, arg)?;
            if path.is_empty() {
                return Ok(false);
            }
            common.args.output = PathBuf::from(path);
            common.args.output_explicit = true;
        }
        "-e" => {
            let symbol = required_value(argv, arg)?;
            if symbol.is_empty() {
                return Ok(false);
            }
            common.args.entry.set_explicit(symbol);
        }
        "-u" => dynamic.args.undefined.push(required_value(argv, arg)?.into()),
        "-S" => common.args.strip_debug = true,
        "-x" => common.args.discard_locals = true,
        "-demangle" => {
            diagnostics.set_demangle(true);
            macho.demangle = true;
        }
        // `-fatal_warnings`, which would keep the warnings, is not one of these words.
        "-w" => {
            diagnostics.silence();
            common.args.no_warnings = true;
        }
        "-mllvm" => {
            let option = required_value(argv, arg)?;
            bald_args_lto::backend_option(arg, option, &mut common.args.llvm_options, &mut link.args.plugin_opts)?;
        }
        "-L" => input.lib_dirs.push(PathBuf::from(required_value(argv, arg)?)),
        "-F" => frameworks(required_value(argv, arg)?, common, dynamic, macho),
        _ => return Ok(false),
    }
    Ok(true)
}

/// Options with a value in the same word, which no other word may start like.
fn joined<'arg>(
    arg: &'arg str,
    input: &mut InputState<'arg>,
    common: &mut CommonState<'arg>,
    dynamic: &mut ElfDynamicState,
    macho: &mut MachoArgs,
) -> bool {
    if let Some(directory) = arg.strip_prefix("-L") {
        input.lib_dirs.push(PathBuf::from(directory));
    } else if let Some(directory) = arg.strip_prefix("-F") {
        frameworks(directory, common, dynamic, macho);
    } else if arg.starts_with("-lazy") || arg == "-load_hidden" {
        // The first are old names, with a warning.
        return false;
    } else if let Some(name) = arg.strip_prefix("-l") {
        input.push(InputKind::Lib(name.to_owned()));
    } else if let Some(count) = arg.strip_prefix("--threads=") {
        let grammar = Grammar::select(common.mode.lld(), common.llvm_grammar);
        return common.threads.apply::<{ bald_pool_policy::MAX_THREADS }>(Request::Count(count), grammar).is_ok();
    } else {
        return false;
    }
    true
}

fn frameworks(directory: &str, common: &CommonState<'_>, dynamic: &mut ElfDynamicState, macho: &mut MachoArgs) {
    macho.framework_dirs.push(PathBuf::from(directory));
    dynamic.push_filter(directory, common.mode.lld());
}

/// Read one word, and those after it that are its values. An error or `false`
/// leaves them all to the other handlers, which report what is wrong. Until
/// then this changes nothing that they don't set again.
#[expect(clippy::too_many_arguments, reason = "the parts of the parser state that these options change")]
fn word<'arg, I: Iterator<Item = &'arg str>>(
    arg: &'arg str,
    argv: &mut I,
    diagnostics: &Diagnostics,
    input: &mut InputState<'arg>,
    common: &mut CommonState<'arg>,
    link: &mut ElfLinkState,
    dynamic: &mut ElfDynamicState,
    macho: &mut MachoArgs,
    versions: &mut DylibVersions<'arg>,
) -> Result<bool> {
    if arg.is_empty() {
        return Ok(false);
    }
    if arg == "-" || !arg.starts_with('-') {
        input.push_file(arg);
        return Ok(true);
    }
    Ok(shared(arg, argv, diagnostics, input, common, link, dynamic, macho)?
        || versions.take_option(arg, argv)
        || setting::take(arg, argv, common, macho)?
        || lists::take(arg, argv, common, macho)?
        || library::take(arg, argv, input, macho)?
        || joined(arg, input, common, dynamic, macho))
}

/// Read words from the front, and count those that are done.
#[expect(clippy::too_many_arguments, reason = "the parts of the parser state that these options change")]
fn read<'arg, I: Iterator<Item = &'arg str> + Place>(
    mut rest: I,
    diagnostics: &Diagnostics,
    input: &mut InputState<'arg>,
    common: &mut CommonState<'arg>,
    link: &mut ElfLinkState,
    dynamic: &mut ElfDynamicState,
    macho: &mut MachoArgs,
    versions: &mut DylibVersions<'arg>,
) -> usize {
    let mut done = 0;
    while let Some(arg) = rest.next() {
        match word(arg, &mut rest, diagnostics, input, common, link, dynamic, macho, versions) {
            Ok(true) => done = rest.place(),
            Ok(false) | Err(_) => break,
        }
    }
    done
}

/// `read` for the state of a parser. In a command that is not for ld64, `before`
/// words are done, and in the others none. It leaves words that are not UTF-8 to
/// the other handlers.
pub fn front<'arg>(
    words: &[&'arg str],
    before: usize,
    diagnostics: &Diagnostics,
    state: &mut ParseState<'arg>,
    versions: &mut DylibVersions<'arg>,
) -> usize {
    if !state.macho.ld64_syntax || state.input.native_argv.active() {
        return before;
    }
    read(
        Rest { words, at: 0 },
        diagnostics,
        &mut state.input,
        &mut state.common,
        &mut state.elf_link,
        &mut state.elf_dynamic,
        &mut state.macho,
        versions,
    )
}
