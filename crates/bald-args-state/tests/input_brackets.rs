#![cfg(kani)]

use Bracket::{EndGroup, EndLib, StartGroup, StartLib};
use bald_args_brackets::Bracket;
use bald_args_common::InputKind;
use bald_args_state::InputState;

// LLVM ELF Driver.cpp::createFiles keeps inLib independent of isInGroup.
#[derive(Clone, Copy, kani::Arbitrary)]
enum Position {
    Outside,
    Group,
    Library,
    UngroupedLibrary,
}

impl Position {
    fn grouped(self) -> bool {
        matches!(self, Self::Group | Self::Library)
    }

    fn lazy(self) -> bool {
        matches!(self, Self::Library | Self::UngroupedLibrary)
    }

    fn step(self, token: Bracket) -> (Self, Option<&'static str>) {
        use Position::{Group, Library, Outside, UngroupedLibrary};
        match (self, token) {
            (Outside, StartGroup) => (Group, None),
            (Outside, EndGroup) => (Outside, Some("stray --end-group")),
            (Outside, StartLib) => (Library, None),
            (Outside, EndLib) => (Outside, Some("stray --end-lib")),

            (Group, StartGroup) => (Group, Some("nested --start-group")),
            (Group, EndGroup) => (Outside, None),
            (Group, StartLib) => (Library, Some("may not nest --start-lib in --start-group")),
            (Group, EndLib) => (Outside, Some("stray --end-lib")),

            (Library, StartGroup) => (Library, Some("nested --start-group")),
            (Library, EndGroup) => (UngroupedLibrary, None),
            (Library, StartLib) => (Library, Some("nested --start-lib")),
            (Library, EndLib) => (Outside, None),

            (UngroupedLibrary, StartGroup) => (Library, None),
            (UngroupedLibrary, EndGroup) => (UngroupedLibrary, Some("stray --end-group")),
            (UngroupedLibrary, StartLib) => (Library, Some("nested --start-lib")),
            (UngroupedLibrary, EndLib) => (Outside, None),
        }
    }
}

fn check(input: &InputState<'_>, position: Position, ordinal: u32, error: Option<&str>) {
    let file = input.input::<true>(InputKind::File("member.o".into()));
    let group = if position.grouped() { ordinal } else { 0 };
    assert_eq!(input.groups.lld_error(), error);
    assert_eq!(input.group(), group);
    assert_eq!(file.group, group);
    assert_eq!(file.lazy, position.lazy());
    assert_eq!(input.named_file_position(0).lazy, position.lazy());
}

#[kani::proof]
fn lld_input_bracket_defaults() {
    let input = InputState { groups: bald_args_brackets::InputGroups::new(true), ..Default::default() };
    check(&input, Position::Outside, 0, None);
}

#[kani::proof]
#[kani::unwind(48)]
fn lld_input_bracket_step() {
    let position: Position = kani::any();
    let mut input = InputState { groups: bald_args_brackets::InputGroups::new(true), ..Default::default() };
    let ordinal = u32::from(!matches!(position, Position::Outside));
    match position {
        Position::Outside => {}
        _ => {
            let opener = if position.lazy() { StartLib } else { StartGroup };
            input.groups.advance(opener).unwrap();
            if !position.grouped() {
                input.groups.advance(EndGroup).unwrap();
            }
        }
    }
    // LldBrackets keeps the first misuse; tests/lld_brackets.rs checks that
    // every later bracket preserves it. Each position is reached without one.
    check(&input, position, ordinal, None);

    let token = match kani::any::<(bool, bool)>() {
        (false, false) => StartGroup,
        (false, true) => EndGroup,
        (true, false) => StartLib,
        (true, true) => EndLib,
    };
    let (next, error) = position.step(token);
    let allocates = !position.grouped() && next.grouped();
    assert!(input.groups.advance(token).is_ok());
    check(&input, next, ordinal + u32::from(allocates), error);
    kani::cover!(error.is_none() && next.lazy() && !next.grouped(), "a lazy file outside a group");
    kani::cover!(error.is_none() && position.lazy() && allocates, "an ungrouped lazy file can rejoin a group");
}
