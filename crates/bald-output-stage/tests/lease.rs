#![cfg(target_os = "linux")]

use bald_output_stage::staging::{ReuseRefusal, check_unused};
use std::fs::File;
use std::os::unix::fs::OpenOptionsExt as _;

#[test]
fn probe_refuses_a_second_open_and_releases_a_granted_lease() {
    let file = tempfile::NamedTempFile::new().unwrap();
    if let Err(err) = check_unused(file.as_file()) {
        assert!(matches!(err, ReuseRefusal::OverlayFs | ReuseRefusal::ExclusiveLease(_)));
        return;
    }
    let open = || File::options().read(true).custom_flags(libc::O_NONBLOCK).open(file.path()).unwrap();
    let other = open();
    assert!(matches!(check_unused(file.as_file()), Err(ReuseRefusal::ExclusiveLease(_))));
    drop(other);
    check_unused(file.as_file()).unwrap();
    drop(open());
}
