use bald_args_brackets::Bracket::{EndGroup, EndLib, StartGroup, StartLib};
use bald_args_brackets::InputGroups;

#[test]
fn only_top_level_openers_allocate_gnu_scan_groups() {
    let mut groups = InputGroups::default();
    for (event, group, operand, lazy) in [
        (StartLib, 0, 1, true),
        (EndLib, 0, 0, false),
        (StartGroup, 2, 2, false),
        (StartLib, 2, 2, true),
        (EndLib, 2, 2, false),
        (StartGroup, 2, 2, false),
        (StartLib, 2, 2, true),
        (EndLib, 2, 2, false),
        (EndGroup, 2, 2, false),
        (EndGroup, 0, 0, false),
        (StartLib, 0, 3, true),
        (EndLib, 0, 0, false),
    ] {
        groups.advance(event).unwrap();
        assert_eq!((groups.group(), groups.operand_group(), groups.lazy()), (group, operand, lazy));
    }
    assert_eq!(groups.gnu_unclosed(), 0);
    assert_eq!(groups.lib_error(), None);
}

/// Groups nest freely, but a --start-lib inside another or a stray
/// --end-lib is an error, as in gold.
#[test]
fn gnu_libraries_may_not_nest() {
    for (events, error) in [
        (&[EndLib][..], "stray --end-lib"),
        (&[StartLib, StartLib, EndLib, EndLib], "nested --start-lib"),
        (&[StartGroup, StartLib, StartGroup, StartLib], "nested --start-lib"),
        (&[StartGroup, StartGroup, EndLib], "stray --end-lib"),
    ] {
        let mut groups = InputGroups::default();
        for &event in events {
            let _ = groups.advance(event);
        }
        assert_eq!(groups.lib_error(), Some(error), "{:?}", events.len());
    }
}
