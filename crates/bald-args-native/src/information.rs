//! A link can pick a different frontend after native option parsing.
use crate::rejected::RejectedElfInputs;
use bald_args_state::{ParseState, PrintRequest, ShortVersion};
use bald_input_format::InputFormat;
use std::io::Write as _;
use std::ops::ControlFlow;

pub struct LinkParse<'arg> {
    pub rejected_inputs: Option<RejectedElfInputs<'arg>>,
    pub frontend: Option<InputFormat>,
    pub version_banner: Option<String>,
    automatic: bool,
}

impl From<Option<InputFormat>> for LinkParse<'_> {
    fn from(frontend: Option<InputFormat>) -> Self {
        Self { rejected_inputs: None, frontend, automatic: frontend.is_none(), version_banner: None }
    }
}

impl LinkParse<'_> {
    #[cold]
    pub fn reject<T>(self, wasm: impl FnOnce(bool) -> Option<T>, native: impl FnOnce(Option<String>) -> T) -> T {
        if self.automatic
            && matches!(self.frontend, None | Some(InputFormat::Wasm))
            && let Some(reply) = wasm(self.frontend.is_none())
        {
            return reply;
        }
        native(self.version_banner)
    }
}

/// Short version options continue when positional inputs are present. Delay stdout for
/// a link until the runtime knows both the frontend and whether stdout carries an image.
pub fn short_version(
    state: &ParseState<'_>,
    elf_lld: bool,
    version: impl FnOnce() -> String,
    pending: Option<&mut Option<String>>,
) -> ControlFlow<String> {
    match ShortVersion::select(state.common.print_version, state.macho.ld64_syntax, elf_lld, &state.input.inputs) {
        ShortVersion::Silent => {}
        ShortVersion::Stderr => {
            let _ = write!(std::io::stderr(), "{}", version());
        }
        ShortVersion::Stop => return ControlFlow::Break(version()),
        ShortVersion::Continue => {
            if let Some(slot) = pending {
                *slot = Some(version());
            } else {
                let _ = write!(std::io::stdout(), "{}", version());
            }
        }
    }
    ControlFlow::Continue(())
}

pub fn address_error_banner(
    state: &ParseState<'_>,
    version: impl FnOnce() -> String,
    pending: Option<&mut Option<String>>,
) {
    if state.common.print_version || matches!(state.common.deferred_print, Some(PrintRequest::Version)) {
        if let Some(slot) = pending {
            *slot = Some(version());
        } else {
            let _ = write!(std::io::stdout(), "{}", version());
        }
    }
}
