#![cfg(kani)]

use bald_elf_error_policy::check_filtees;

#[kani::proof]
#[kani::unwind(3)]
fn non_shared_filtee_diagnostics_follow_driver_order_and_limit() {
    let (filter, aux, shared, lld): (bool, bool, bool, bool) = kani::any();
    let limit: usize = kani::any();
    // An explicitly empty filtee name is still an occurrence of the option.
    let names = [String::new()];
    let actual =
        check_filtees(shared, &names[..usize::from(filter)], &names[..usize::from(aux)], lld.then_some(limit)).err();
    let expected = if shared || !(filter || aux) {
        None
    } else if !filter {
        Some("-f may not be used without -shared")
    } else if lld && aux {
        if limit == 1 {
            Some(
                "-F may not be used without -shared\ntoo many errors emitted, stopping now (use --error-limit=0 to see all errors)",
            )
        } else {
            Some("-F may not be used without -shared\n-f may not be used without -shared")
        }
    } else {
        Some("-F may not be used without -shared")
    };
    assert_eq!(actual.is_some(), expected.is_some());
    if let (Some(actual), Some(expected)) = (actual, expected) {
        assert_eq!(actual.len(), expected.len());
        let index: usize = kani::any();
        if index < actual.len() {
            assert_eq!(actual.as_bytes()[index], expected.as_bytes()[index]);
        }
    }
    kani::cover!(filter && aux && !shared && lld && limit == 1);
    kani::cover!(filter && aux && !shared && !lld);
    kani::cover!(filter && aux && shared && actual.is_none());
}
