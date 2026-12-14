use super::{Path, dispatch};
use std::cell::Cell;

// Exercise final and relocatable map dispatch. File and stdout operations
// return independent tagged errors so a later failure cannot mask the first.
#[kani::proof]
#[kani::unwind(3)]
fn failed_map_file_stops_both_linkers_before_stdout() {
    let (lld, file, print, cref, fail_file, fail_print): (bool, bool, bool, bool, bool, bool) = kani::any();
    let path = if kani::any() { Path::new("out.map") } else { Path::new("lib/a.map") };
    let input: [u8; 2] = kani::any();
    let refs = if cref { &input[1..] } else { &[] };
    let events = Cell::new(0u8);
    let expected = [input[0], u8::from(lld)];
    let check_map = |bytes: &[u8]| {
        assert!(bytes.len() == 2 && bytes[0] == expected[0] && bytes[1] == expected[1]);
    };
    let tag: u32 = kani::any();
    let result = dispatch(
        (file.then_some(path), print),
        lld,
        refs,
        |mode| {
            assert!(events.replace(1) == 0);
            assert!(mode == lld);
            [input[0], u8::from(mode)]
        },
        |dest, bytes| {
            assert!(events.replace(2) == 1);
            assert!(dest.as_os_str().as_encoded_bytes().as_ptr() == path.as_os_str().as_encoded_bytes().as_ptr());
            check_map(bytes);
            if fail_file { Err((false, tag)) } else { Ok(()) }
        },
        |bytes| {
            let previous = events.replace(3);
            if print {
                assert!(previous == if file { 2 } else { 1 });
                check_map(bytes);
            } else {
                assert!(previous == 0 && bytes.len() == 1 && bytes[0] == input[1]);
            }
            if fail_print { Err((true, tag)) } else { Ok(()) }
        },
    );
    let file_failed = file && fail_file;
    let prints = !file_failed && (print || (!file && cref));
    let wanted = if file_failed {
        Err((false, tag))
    } else if prints && fail_print {
        Err((true, tag))
    } else {
        Ok(())
    };
    assert!(result == wanted);
    assert!(
        events.get()
            == if prints {
                3
            } else if file {
                2
            } else {
                0
            }
    );
    kani::cover!(file_failed && !lld && print && fail_print, "GNU file failure takes precedence");
    kani::cover!(file_failed && lld, "LLD file failure");
    kani::cover!(file && prints && result.is_ok(), "map file followed by stdout");
    kani::cover!(file && prints && result.is_err(), "stdout error after successful file");
    kani::cover!(!file && !print && cref && prints, "cross-reference without a map");
    kani::cover!(!file && !print && !cref, "no output requested");
}
