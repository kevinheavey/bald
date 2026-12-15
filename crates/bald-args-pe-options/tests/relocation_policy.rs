#[cfg(kani)]
pub mod support;

use bald_args_diagnostics::Diagnostics;
use bald_args_pe_options::pe;
#[cfg(not(kani))]
use bald_args_pe_options::slash;
use bald_args_state::ParseState;

#[cfg(not(kani))]
#[test]
fn coff_relocation_switches_preserve_independent_requests_until_finalization() {
    let diagnostics = Diagnostics::default();
    for fixed in [false, true] {
        for dynamic in [None, Some(false), Some(true)] {
            for (word, expected_fixed, expected_dynamic) in [
                ("/FIXED", true, dynamic),
                ("/fixed:no", false, dynamic),
                ("/DYNAMICBASE", fixed, Some(true)),
                ("/dynamicbase:no", fixed, Some(false)),
            ] {
                let mut state = ParseState::default();
                state.pe.fixed = fixed;
                state.pe.dynamic_base = dynamic;
                assert!(pe::handle(word, &mut state, &diagnostics, pe::Syntax::LldLink).unwrap());
                assert_eq!((state.pe.fixed, state.pe.dynamic_base), (expected_fixed, expected_dynamic));
                let flags = slash::Flags::for_program(Some("lld-link".as_ref()));
                let result = slash::finish(&mut state, flags);
                if expected_fixed && expected_dynamic == Some(true) {
                    assert_eq!(result.unwrap_err().to_string(), "/FIXED must not be specified with /DYNAMICBASE");
                } else {
                    result.unwrap();
                }
                assert_eq!((state.pe.fixed, state.pe.dynamic_base), (expected_fixed, expected_dynamic));
            }
        }
    }
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, support::unexpected_trace)]
#[kani::unwind(18)]
fn coff_fixed_and_dynamicbase_replace_only_their_own_option() {
    let mut state = std::mem::ManuallyDrop::new(ParseState::default());
    let fixed: bool = kani::any();
    let dynamic: Option<bool> = kani::any();
    state.pe.fixed = fixed;
    state.pe.dynamic_base = dynamic;
    let set_fixed: bool = kani::any();
    let enable: bool = kani::any();
    let diag = Diagnostics::default();
    let result = match (set_fixed, enable) {
        (true, true) => pe::handle("/FIXED", &mut state, &diag, pe::Syntax::LldLink),
        (true, false) => pe::handle("/fixed:no", &mut state, &diag, pe::Syntax::LldLink),
        (false, true) => pe::handle("/DYNAMICBASE", &mut state, &diag, pe::Syntax::LldLink),
        (false, false) => pe::handle("/dynamicbase:no", &mut state, &diag, pe::Syntax::LldLink),
    };
    assert!(matches!(result, Ok(true)));
    assert_eq!(state.pe.fixed, if set_fixed { enable } else { fixed });
    assert_eq!(state.pe.dynamic_base, if set_fixed { dynamic } else { Some(enable) });
}
