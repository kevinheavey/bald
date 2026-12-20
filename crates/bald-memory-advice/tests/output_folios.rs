//! A separate test executable confines the process-wide prctl to this test.
#![cfg(target_os = "linux")]

use bald_memory_advice::{keep_thp_off, output_folios_if};
use nix::sys::prctl::{get_thp_disable, set_thp_disable};

#[test]
fn output_folios_only_lift_the_linkers_policy_while_writing() {
    let Ok(false) = get_thp_disable() else { return };
    if set_thp_disable(true).is_err() {
        return;
    }
    // A process that did not install the linker policy stays untouched.
    {
        let _pages = output_folios_if(|| panic!("unexpected output probe"));
        assert!(get_thp_disable().unwrap());
    }
    keep_thp_off();
    {
        let _pages = output_folios_if(|| false);
        assert!(get_thp_disable().unwrap());
    }
    {
        let _pages = output_folios_if(|| true);
        assert!(!get_thp_disable().unwrap());
    }
    assert!(get_thp_disable().unwrap());

    // An error exit drops the guard too.
    let write = || -> Result<(), ()> {
        let _pages = output_folios_if(|| true);
        assert!(!get_thp_disable().unwrap());
        Err(())
    };
    assert_eq!(write(), Err(()));
    assert!(get_thp_disable().unwrap());

    set_thp_disable(false).unwrap();
    drop(output_folios_if(|| true));
    assert!(!get_thp_disable().unwrap());
}
