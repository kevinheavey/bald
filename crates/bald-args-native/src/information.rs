//! A link can pick a different frontend after native option parsing.
use bald_args_state::{ParseState, PrintRequest};
use bald_input_format::InputFormat;
use std::io::Write as _;
use std::ops::ControlFlow;

pub struct LinkParse {
    pub frontend: Option<InputFormat>,
    pub version_banner: Option<String>,
    automatic: bool,
}

impl From<Option<InputFormat>> for LinkParse {
    fn from(frontend: Option<InputFormat>) -> Self {
        Self { frontend, automatic: frontend.is_none(), version_banner: None }
    }
}

impl LinkParse {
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
    version: impl FnOnce() -> String,
    pending: Option<&mut Option<String>>,
) -> ControlFlow<String> {
    if state.common.print_version {
        if state.macho.ld64_syntax {
            let _ = write!(std::io::stderr(), "{}", version());
        } else if state.input.inputs.is_empty() {
            return ControlFlow::Break(version());
        } else if let Some(slot) = pending {
            *slot = Some(version());
        } else {
            let _ = write!(std::io::stdout(), "{}", version());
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
