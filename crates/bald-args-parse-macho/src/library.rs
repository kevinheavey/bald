//! Options that name an input, or say how archives are searched.
use anyhow::{Error, Result};
use bald_args_common::{Input, InputKind};
use bald_args_macho::MachoArgs;
use bald_args_state::InputState;
use bald_args_values::required_value;

/// How an option before `_library`, `_framework` or `-l` loads its library.
#[derive(Clone, Copy)]
enum Use {
    Weak,
    /// Kept, whatever `-dead_strip_dylibs` finds.
    Needed,
    Reexport,
    /// Loaded with LC_LOAD_UPWARD_DYLIB.
    Upward,
    /// An archive whose globals become private externs.
    Hidden,
}

impl Use {
    fn parse(arg: &str) -> Option<(Self, &str)> {
        if let Some(rest) = arg.strip_prefix("-weak") {
            Some((Self::Weak, rest))
        } else if let Some(rest) = arg.strip_prefix("-needed") {
            Some((Self::Needed, rest))
        } else if let Some(rest) = arg.strip_prefix("-reexport") {
            Some((Self::Reexport, rest))
        } else if let Some(rest) = arg.strip_prefix("-upward") {
            Some((Self::Upward, rest))
        } else {
            arg.strip_prefix("-hidden").map(|rest| (Self::Hidden, rest))
        }
    }

    /// Add an input like `-l`, `-framework` or a path, whose index says how it is loaded.
    fn push<'arg>(self, input: &mut InputState<'arg>, macho: &mut MachoArgs, kind: InputKind<'arg>) {
        let at = input.inputs.len();
        match self {
            Self::Weak => {
                let weak = Input { weak: true, ..input.input::<false>(kind) };
                input.inputs.push(weak);
                return;
            }
            Self::Needed => macho.needed_inputs.push(at),
            Self::Reexport => macho.reexport_inputs.push(at),
            Self::Upward => macho.upward_inputs.push(at),
            Self::Hidden => macho.hidden_inputs.push(at),
        }
        input.push(kind);
    }
}

pub fn take<'arg, I: Iterator<Item = &'arg str>>(
    arg: &str,
    argv: &mut I,
    input: &mut InputState<'arg>,
    macho: &mut MachoArgs,
) -> Result<bool> {
    match arg {
        "-framework" => input.push(InputKind::Framework(required_value(argv, arg)?.to_owned())),
        // Not positional: ld64 loads every archive in full, wherever the
        // flag appears.
        "-all_load" => macho.all_load = true,
        // Pull every archive member that defines an Objective-C class or
        // category, even if nothing references it. A category adds methods
        // to a class that already exists, so nothing ever refers to the
        // member by symbol and normal archive extraction leaves it out: the
        // program then fails at runtime with an unrecognised selector.
        "-ObjC" => macho.objc_load = true,
        "-force_load" => {
            let value = required_value(argv, arg)?;
            let kind = match input.native_argv.operand(value).map_err(Error::msg)? {
                Some(path) => InputKind::NativeFile(path),
                None => InputKind::File(value.into()),
            };
            let whole = Input { whole_archive: true, ..input.input::<false>(kind) };
            input.inputs.push(whole);
        }
        _ => {
            let Some((how, rest)) = Use::parse(arg) else { return Ok(false) };
            let kind = if let Some(name) = rest.strip_prefix("-l") {
                InputKind::Lib(name.to_owned())
            } else if matches!(how, Use::Hidden) {
                return Ok(false);
            } else if rest == "_library" {
                InputKind::File(required_value(argv, arg)?.into())
            } else if rest == "_framework" {
                InputKind::Framework(required_value(argv, arg)?.to_owned())
            } else {
                return Ok(false);
            };
            how.push(input, macho, kind);
        }
    }
    Ok(true)
}
