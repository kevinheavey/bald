use bald_args_diagnostics::Diagnostics;
use bald_args_pe_options::pe;
use bald_args_pe_options::slash;
use bald_args_state::ParseState;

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
