#![cfg(kani)]

use bald_args_pe_mingw::handle;
use bald_args_state::ParseState;
use std::mem::ManuallyDrop;

pub fn unexpected_format(_: std::fmt::Arguments<'_>) -> String {
    panic!("a valid auto-import switch formatted an error")
}

pub fn unexpected_error_drop(_: &mut anyhow::Error) {
    panic!("a valid auto-import switch discarded an error")
}

#[kani::proof]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_error_drop)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(16)]
fn coff_auto_import_keeps_the_last_explicit_request_in_either_mingw_order() {
    let mut state = ManuallyDrop::new(ParseState::default());
    let prior: Option<bool> = kani::any();
    let runtime_relocations: bool = kani::any();
    state.pe.auto_import = prior;
    state.pe.disable_runtime_pseudo_reloc = !runtime_relocations;
    let select_mode: bool = kani::any();
    let mode_first: bool = kani::any();
    let explicit: Option<bool> = kani::any();
    if select_mode && mode_first {
        state.pe.use_lld_mingw();
    }
    if let Some(enable) = explicit {
        let parsed =
            if enable { handle("/auto-import", &mut state, true) } else { handle("/auto-import:no", &mut state, true) };
        assert!(matches!(*ManuallyDrop::new(parsed), Ok(true)));
    }
    if select_mode && !mode_first {
        state.pe.use_lld_mingw();
    }
    let expected = explicit.or(prior).or(select_mode.then_some(true));
    assert_eq!(state.pe.auto_import, expected);
    assert_eq!(state.pe.eager_auto_import(), expected == Some(true));
    assert_eq!(state.pe.lld_mingw, select_mode);
    assert_eq!(!state.pe.disable_runtime_pseudo_reloc, runtime_relocations);
    kani::cover!(explicit == Some(false) && select_mode && !mode_first);
    kani::cover!(explicit.is_none() && prior.is_none() && select_mode);
}
