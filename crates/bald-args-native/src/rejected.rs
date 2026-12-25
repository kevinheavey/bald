//! Retain the input-reading phase of an ELF LLD invocation rejected during parsing.
use bald_args_macho::MachoArgs;
use bald_args_state::{ElfLinkState, InputState, ParseState, PrintRequest};
use bald_args_values::expand_sysroot_path;
use bald_input_format::InputFormat;
use bald_script_text::lld_directory;

/// LLD reads inputs after option-value diagnostics and before output-mode diagnostics.
pub enum RejectedElfInputs<'arg> {
    AfterFormatError(Box<ParseState<'arg>>),
    BeforeModeError(Box<ParseState<'arg>>),
}

impl RejectedElfInputs<'_> {
    #[cold]
    pub fn applies_to(&self, par: &bald_par::Par, target: Option<InputFormat>) -> bool {
        let (Self::AfterFormatError(state) | Self::BeforeModeError(state)) = self;
        target.or_else(|| super::input_format(par, state)).is_none_or(|format| format == InputFormat::Elf)
    }
}

impl<'arg> RejectedElfInputs<'arg> {
    #[cold]
    pub fn prepare(&mut self) {
        let (RejectedElfInputs::AfterFormatError(state) | RejectedElfInputs::BeforeModeError(state)) = self;
        if state.input.default_dirlist.is_some() {
            state.common.information.no_standard_libraries = true;
            state.input.finish_default_dirlist();
        }
        bald_args_startup::prepend(state);
        bald_args_common::finish_library_search(&mut state.input.inputs, state.common.mode.relocatable());
        let lld = state.common.mode.lld();
        normalize_input_paths(&mut state.input, &state.elf_link, &state.macho, lld);
    }

    #[cold]
    pub fn mode_error(slot: Option<&mut Option<Self>>, state: ParseState<'arg>, pe_gnu: bool) {
        if let Some(slot) = slot
            && super::is_elf_lld(&state, pe_gnu)
        {
            *slot = Some(Self::BeforeModeError(Box::new(state)));
        }
    }
    #[cold]
    pub fn format_error(slot: Option<&mut Option<Self>>, state: ParseState<'arg>, pe_gnu: bool) {
        if let Some(slot) = slot
            && super::is_elf_lld(&state, pe_gnu)
        {
            *slot = Some(Self::AfterFormatError(Box::new(state)));
        }
    }
    #[cold]
    pub fn version_on_error(
        slot: Option<&mut Option<Self>>,
        link_banner: Option<&mut Option<String>>,
        version: impl FnOnce() -> String,
    ) {
        if let Some(slot) = slot
            && let Some(RejectedElfInputs::AfterFormatError(state)) = slot
        {
            let long_version = matches!(state.common.deferred_print, Some(PrintRequest::Version));
            if (long_version || state.common.print_version)
                && let Some(banner) = link_banner
            {
                *banner = Some(version());
            }
            if long_version || (state.common.print_version && !state.input.inputs.iter().any(|input| input.direct)) {
                *slot = None;
            }
        }
    }
}

/// ELF LLD help terminates before validation of the selected format.
pub fn format_to_check<'a>(state: &'a ParseState<'_>, pe_gnu: bool) -> Option<&'a str> {
    state.common.information.output_format.as_deref().filter(|_| {
        !matches!(state.common.deferred_print, Some(PrintRequest::Help)) || !super::is_elf_lld(state, pe_gnu)
    })
}

pub fn normalize_input_paths(input: &mut InputState<'_>, link: &ElfLinkState, macho: &MachoArgs, lld: bool) {
    // Resolve explicit SDK inputs before format detection opens them.
    // Both ordinary paths and -force_load use the same positional input.
    if !macho.syslibroot.is_empty() {
        use bald_args_common::InputKind;
        for file in &mut input.inputs {
            let path = match &file.kind {
                InputKind::File(file) => std::path::Path::new(file.as_ref()),
                InputKind::NativeFile(file) => file.as_path(),
                InputKind::ScriptFile(_) | InputKind::Lib(_) | InputKind::Framework(_) => continue,
            };
            if path.extension().is_none_or(|ext| ext != "o")
                && let Ok(relative) = path.strip_prefix("/")
                && let Some(found) = macho.syslibroot.iter().map(|root| root.join(relative)).find(|p| p.exists())
            {
                file.kind = match found.into_os_string().into_string() {
                    Ok(text) => InputKind::File(text.into()),
                    Err(native) => InputKind::NativeFile(native.into()),
                };
            }
        }
    }
    // `=` and `$SYSROOT` are ELF sysroot prefixes; ld64 takes the path as written.
    if macho.ld64_syntax {
        return;
    }
    if !lld {
        bald_args_script::expand_sysroot_inputs(&mut input.inputs, link.args.sysroot.as_deref());
    }
    for directory in &mut input.lib_dirs {
        if lld {
            if let Some(path) = lld_directory(directory, link.args.sysroot.as_deref()) {
                *directory = path;
            }
        } else {
            *directory = expand_sysroot_path(directory, link.args.sysroot.as_deref());
        }
    }
}
