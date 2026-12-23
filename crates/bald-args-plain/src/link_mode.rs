use bald_args_elf::OutputKind;
use bald_args_macho::MachoArgs;
use bald_args_output_mode::OutputMode;
use bald_args_spelling::link_mode::LinkMode;
use bald_args_state::{CommonState, ElfLayoutState, ElfLinkState, InputState, operand::Operand};

pub enum Route<'arg> {
    Switch(LinkMode, Result<(), &'static str>),
    Value(Operand<'arg>),
}

/// Decide whether this word changes output mode, owns an operand, or
/// passes unchanged to the remaining handlers.
#[inline]
pub fn route<'arg>(
    output: &mut OutputMode,
    arg: &str,
    argv: &mut impl Iterator<Item = &'arg str>,
    llvm: bool,
    ld64: bool,
    macho_output: bool,
) -> Option<Route<'arg>> {
    if let Some((mode, result)) = dispatch(output, arg, ld64 || macho_output) {
        return Some(Route::Switch(mode, result));
    }
    Some(Route::Value(Operand::take(arg, argv, llvm, output.lld(), ld64)?))
}

/// Choose the request and commit it before any successful switch's extra
/// effects. Keep the spelling on errors too, for the PE DLL diagnostic.
#[inline]
fn dispatch(output: &mut OutputMode, arg: &str, macho: bool) -> Option<(LinkMode, Result<(), &'static str>)> {
    let mode = LinkMode::parse(arg)?;
    let result = match mode {
        LinkMode::Pie => output.select(OutputKind::Pie, macho),
        LinkMode::Executable => output.select(OutputKind::Executable, macho),
        LinkMode::Shared { .. } => output.select(OutputKind::Shared, macho),
        LinkMode::Relocatable { .. } => output.select(OutputKind::Relocatable, macho),
        LinkMode::Static | LinkMode::Archive | LinkMode::Dynamic => Ok(()),
    };
    Some((mode, result))
}

/// Apply a canonical output-kind or library-search option after driver spelling resolution.
#[expect(clippy::too_many_arguments, reason = "the parts of the parser state that these options change")]
pub fn apply(
    gnu_pe: bool,
    input: &mut InputState<'_>,
    common: &mut CommonState<'_>,
    layout: &mut ElfLayoutState,
    link: &mut ElfLinkState,
    macho: &mut MachoArgs,
    mode: LinkMode,
    result: Result<(), &'static str>,
) -> Result<(), &'static str> {
    let platform = macho.ld64_syntax || macho.output_option.is_some();
    if matches!(mode, LinkMode::Shared { dll: true }) {
        common.args.pe_dll_option = Some("--dll");
    }
    result?;
    match mode {
        // GNU ld's -static ahead of every input makes the whole link static:
        // no shared library links, even after a -Bdynamic. After an input
        // it is a positional -Bstatic, which a later -Bdynamic ends.
        LinkMode::Static => {
            layout.static_mode |= input.inputs.is_empty();
            input.link_static = true;
            macho.static_executable = !common.mode.relocatable();
            if macho.static_executable && platform {
                common.mode.set_platform_shared::<false>();
                macho.bundle = false;
            }
        }
        // Positional library-search toggles (GNU ld / Solaris ld spellings):
        // they steer the inputs after them between lib<name>.a and
        // lib<name>.so, and refuse a shared library named under -Bstatic.
        LinkMode::Archive => {
            if !common.mode.lld() {
                layout.static_mode |= input.inputs.is_empty();
            }
            input.link_static = true;
        }
        LinkMode::Dynamic => input.link_static = false,
        LinkMode::Pie => (macho.no_pie, macho.pie) = (macho.no_pie && !platform, true),
        LinkMode::Executable | LinkMode::Shared { .. } => {}
        // GNU -Ur also binds start/stop symbols within this partial output.
        LinkMode::Relocatable { constructors } => {
            macho.bundle &= !platform;
            // GNU's -r also does what -Bstatic and -N do, which shows if -no-pie or
            // -shared later replaces the partial output (gold and mold keep -r).
            if !common.mode.lld() && !platform && !gnu_pe {
                input.link_static = true;
                if !common.gold_or_mold {
                    bald_args_values::magic_mode::<true, true>(layout, false);
                }
            }
            macho.static_executable = false;
            link.args.relocatable_constructors |= constructors;
        }
    }
    Ok(())
}
