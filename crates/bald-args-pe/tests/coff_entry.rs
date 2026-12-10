#![cfg(kani)]
use bald_args_pe::entry::Request;

#[kani::proof]
fn every_coff_entry_transition_preserves_the_winning_name_and_omission_rule() {
    let start: u8 = kani::any();
    kani::assume(start < 5);
    let mut request = match start {
        0 => Request::Enabled,
        1 => Request::Omitted,
        2 => Request::NamedAfterOmission,
        3 => Request::MissingName { omitted: false },
        _ => Request::MissingName { omitted: true },
    };
    let saw_omission = matches!(start, 1 | 2 | 4);
    let missing = start >= 3;
    let native = kani::any();
    let initial = request.resolve(native);
    assert_eq!(initial.omitted(), start == 1 || start == 4 || start == 2 && !native);
    assert_eq!(initial.validate_name().is_err(), missing);

    let event: u8 = kani::any();
    kani::assume(event < 5);
    let (omitted, invalid, saw_omission) = match event {
        0 => {
            request.coff_name("name");
            (saw_omission && !native, false, saw_omission)
        }
        1 => {
            request.coff_name("");
            (saw_omission, true, saw_omission)
        }
        2 => {
            request.omit();
            (true, missing, true)
        }
        3 => {
            request.mingw_name("");
            (true, false, true)
        }
        _ => {
            request.mingw_name("name");
            (false, false, false)
        }
    };
    let result = request.resolve(native);
    assert_eq!(result.omitted(), omitted);
    assert_eq!(result.validate_name().is_err(), invalid);
    // Both observed outputs can coincide in one personality. A later COFF name
    // exposes whether the reducer kept the history needed by the other one.
    request.coff_name("next");
    assert_eq!(request.resolve(false).omitted(), saw_omission);
    assert!(!request.resolve(true).omitted());
    assert!(request.resolve(native).validate_name().is_ok());
    kani::cover!(start == 4 && event == 0 && !native);
}
