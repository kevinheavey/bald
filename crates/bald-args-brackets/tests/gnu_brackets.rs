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
}
