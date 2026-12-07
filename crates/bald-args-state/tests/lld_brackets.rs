use bald_args_state::brackets::{Bracket, LldBrackets};

#[test]
fn all_short_bracket_sequences_preserve_the_first_diagnostic() {
    let events = [Bracket::StartGroup, Bracket::EndGroup, Bracket::StartLib, Bracket::EndLib];
    // Rows are the LLD (in_lib, in_group) flags 00, 01, 10, 11, in that order.
    let transitions = [
        [Ok(1), Err("stray --end-group"), Ok(3), Err("stray --end-lib")],
        [Err("nested --start-group"), Ok(0), Err("may not nest --start-lib in --start-group"), Err("stray --end-lib")],
        [Ok(3), Err("stray --end-group"), Err("nested --start-lib"), Ok(0)],
        [Err("nested --start-group"), Ok(2), Err("nested --start-lib"), Ok(0)],
    ];
    // Five events reach every live state, take each exit, and continue after an error.
    for mut sequence in 0..4usize.pow(5) {
        let mut brackets = LldBrackets::default();
        let mut expected: Result<usize, &str> = Ok(0);
        for _ in 0..5 {
            let event = sequence % 4;
            sequence /= 4;
            brackets.advance(events[event]);
            expected = expected.and_then(|row| transitions[row][event]);
            assert_eq!(brackets.error(), expected.err());
        }
    }
}
