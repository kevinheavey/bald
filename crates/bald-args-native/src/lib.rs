pub mod elf_output;
pub mod information;
pub mod macho_platform;
pub mod rejected;
use bald_args_elf::OptimizationArgs;
use bald_args_state::ParseState;
use bald_input_format::{DetectFlags, Detection, Files, InputFormat};
use bald_native_argv::PathOption;

pub fn handle<'arg, I: Iterator<Item = &'arg str>>(
    state: &mut ParseState<'_>,
    arg: &str,
    words: &mut bald_args_spelling::JoinedValues<'_, 'arg, I>,
) -> anyhow::Result<bool> {
    if state.input.push_transported_file(arg)? {
        return Ok(true);
    }
    let native = &mut state.input.native_argv;
    let (kind, value) = if let Some(kind) = PathOption::separate(arg) {
        let claimed = words.next_if_map(|word| native.separate_path_value(word).transpose());
        let Some(value) = claimed.transpose().map_err(anyhow::Error::msg)? else { return Ok(false) };
        (kind, value)
    } else if let Some(option) = native.path_option(arg).map_err(anyhow::Error::msg)? {
        option
    } else {
        return Ok(false);
    };
    match kind {
        PathOption::Rpath => state.common.args.rpath.push(value),
        PathOption::OsoPrefix => state.macho.oso_prefix = Some(value),
        PathOption::RpathLink => state.elf_dynamic.args.rpath_link.push(value),
        PathOption::DefaultLibrary => state.pe.directives.push(format!("/defaultlib:{value}")),
    }
    Ok(true)
}

pub fn gold_or_mold(program: Option<&std::ffi::OsStr>) -> bool {
    bald_args_spelling::program::name(program).is_some_and(|name| {
        matches!(name, "ld.gold" | "ld.mold" | "mold") || name.ends_with("-ld.gold") || name.ends_with("-ld.mold")
    })
}

/// A script STARTUP can supply the first input before it has been prepended.
pub fn has_link_inputs(state: &ParseState<'_>) -> bool {
    !state.input.inputs.is_empty()
        || !state.elf_link.args.just_symbols.is_empty()
        || state.script.startup_file.is_some()
        || (state.macho.filelist_given && state.macho.ld64_syntax)
}

// Resolve a native link after a target-dependent option error.
#[cold]
pub fn input_format(par: &bald_par::Par, state: &ParseState<'_>) -> Option<InputFormat> {
    if state.macho.uses_macho_options() {
        return Some(InputFormat::Macho);
    }
    if state.pe.lld_link || state.pe.forces_coff_input() {
        return Some(InputFormat::Coff);
    }
    let remap = OptimizationArgs::remap_rules(&state.optimization.args.remap_inputs);
    let (detected, _, _) = bald_input_format::detect_with_remap(
        par,
        Files { root: state.common.args.chroot.as_deref(), memory: None },
        &state.input.inputs,
        &state.pe.definitions,
        remap.as_deref(),
        DetectFlags { lld: state.common.mode.lld(), open_target: true },
    );
    match detected {
        Detection::Recognized(format) => Some(format),
        Detection::Unknown { .. } | Detection::Unreadable(_) | Detection::AmbiguousBitcode { .. } => None,
    }
}

pub fn is_elf_lld(state: &ParseState<'_>, gnu_pe: bool) -> bool {
    state.common.mode.lld()
        && !gnu_pe
        && !state.pe.lld_link
        && !state.pe.forces_coff_input()
        && !state.macho.uses_macho_options()
}
