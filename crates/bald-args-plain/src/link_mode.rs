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

/// What a switch can change besides the output mode.
struct Settings {
    static_mode: bool,
    link_static: bool,
    static_executable: bool,
    bundle: bool,
    no_pie: bool,
    pie: bool,
    constructors: bool,
}

/// The frontend, and whether an input came before the switch.
struct Context {
    macho: bool,
    gnu_pe: bool,
    first: bool,
}

/// Apply an accepted switch. The result says whether GNU's -r also acts as -N.
fn settle(output: &mut OutputMode, settings: &mut Settings, context: &Context, mode: LinkMode) -> bool {
    match mode {
        // GNU ld's -static ahead of every input makes the whole link static:
        // no shared library links, even after a -Bdynamic. After an input
        // it is a positional -Bstatic, which a later -Bdynamic ends.
        LinkMode::Static => {
            settings.static_mode |= context.first;
            settings.link_static = true;
            settings.static_executable = !output.relocatable();
            if settings.static_executable && context.macho {
                output.set_platform_shared::<false>();
                settings.bundle = false;
            }
        }
        // Positional library-search toggles (GNU ld / Solaris ld spellings):
        // they steer the inputs after them between lib<name>.a and
        // lib<name>.so, and refuse a shared library named under -Bstatic.
        LinkMode::Archive => {
            settings.static_mode |= !output.lld() && context.first;
            settings.link_static = true;
        }
        LinkMode::Dynamic => settings.link_static = false,
        LinkMode::Pie => {
            settings.no_pie &= !context.macho;
            settings.pie = true;
        }
        LinkMode::Executable | LinkMode::Shared { .. } => {}
        // GNU -Ur also binds start/stop symbols within this partial output.
        LinkMode::Relocatable { constructors } => {
            settings.bundle &= !context.macho;
            settings.static_executable = false;
            settings.constructors |= constructors;
            // GNU's -r also does what -Bstatic and -N do, which shows if -no-pie or
            // -shared later replaces the partial output (gold and mold keep -r).
            if !output.lld() && !context.macho && !context.gnu_pe {
                settings.link_static = true;
                return true;
            }
        }
    }
    false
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
    if matches!(mode, LinkMode::Shared { dll: true }) {
        common.args.pe_dll_option = Some("--dll");
    }
    result?;
    let context = Context { macho: macho.uses_macho_options(), gnu_pe, first: input.inputs.is_empty() };
    let mut settings = Settings {
        static_mode: layout.static_mode,
        link_static: input.link_static,
        static_executable: macho.static_executable,
        bundle: macho.bundle,
        no_pie: macho.no_pie,
        pie: macho.pie,
        constructors: link.args.relocatable_constructors,
    };
    if settle(&mut common.mode, &mut settings, &context, mode) && !common.gold_or_mold {
        bald_args_values::magic_mode::<true, true>(layout, false);
    }
    layout.static_mode = settings.static_mode;
    input.link_static = settings.link_static;
    macho.static_executable = settings.static_executable;
    macho.bundle = settings.bundle;
    macho.no_pie = settings.no_pie;
    macho.pie = settings.pie;
    link.args.relocatable_constructors = settings.constructors;
    Ok(())
}
