//! Retain the input-reading phase of an ELF LLD invocation rejected during parsing.
use bald_args_state::{ParseState, PrintRequest};
use bald_args_values::expand_sysroot_path;
use bald_input_format::InputFormat;
use std::path::PathBuf;

/// LLD reads inputs after option-value diagnostics and before output-mode diagnostics.
pub enum RejectedElfInputs<'arg> {
    AfterFormatError(Box<ParseState<'arg>>),
    BeforeModeError(Box<ParseState<'arg>>),
}

impl RejectedElfInputs<'_> {
    #[cold]
    pub fn applies_to(&self, target: Option<InputFormat>) -> bool {
        let (Self::AfterFormatError(state) | Self::BeforeModeError(state)) = self;
        target.or_else(|| super::input_format(state)).is_none_or(|format| format == InputFormat::Elf)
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
        normalize_input_paths(state);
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

pub fn normalize_input_paths(state: &mut ParseState<'_>) {
    // `=` and `$SYSROOT` are ELF sysroot prefixes; ld64 takes the path as written.
    if state.macho.ld64_syntax {
        return;
    }
    bald_args_script::expand_sysroot_inputs(
        &mut state.input.inputs,
        state.elf_link.sysroot.as_deref(),
        state.common.mode.lld(),
    );
    for directory in &mut state.input.lib_dirs {
        if state.common.mode.lld() {
            if directory.as_os_str().as_encoded_bytes().starts_with(b"=")
                && let Some(tail) = directory.to_str().and_then(|path| path.strip_prefix('='))
            {
                *directory = match state.elf_link.sysroot.as_deref().filter(|root| !root.as_os_str().is_empty()) {
                    Some(root) => root.join(tail.trim_start_matches('/')),
                    None => PathBuf::from(tail),
                };
            }
        } else {
            *directory = expand_sysroot_path(directory, state.elf_link.sysroot.as_deref());
        }
    }
}
