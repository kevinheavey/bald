#![cfg(kani)]

use InputBracket::{EndGroup, EndLib, StartGroup, StartLib};
use bald_args_common::InputKind;
use bald_args_state::{InputBracket, InputState};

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

    fn step(self, token: InputBracket) -> (Self, Option<&'static str>) {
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
    let file = input.input(InputKind::File("member.o".into()), true);
    let group = if position.grouped() { ordinal } else { 0 };
    assert_eq!(input.lld_in_group, position.grouped());
    assert_eq!(input.lld_in_lib, position.lazy());
    assert_eq!(input.lld_bracket_error, error);
    assert_eq!(input.groups, ordinal);
    assert_eq!(input.group_depth, u32::from(position.grouped()));
    assert_eq!(input.group(), group);
    assert_eq!(file.group, group);
    assert_eq!(file.lazy, position.lazy());
    assert_eq!(input.named_file_position(0).lazy, position.lazy());
}

#[kani::proof]
fn lld_input_bracket_defaults() {
    check(&InputState::default(), Position::Outside, 0, None);
}

#[kani::proof]
#[kani::unwind(48)]
fn lld_input_bracket_step() {
    let position: Position = kani::any();
    let ordinal: u32 = kani::any();
    let mut input = InputState::default();
    match position {
        Position::Outside => input.groups = ordinal,
        _ => {
            kani::assume(ordinal > 0);
            input.groups = ordinal - 1;
            let opener = if position.lazy() { StartLib } else { StartGroup };
            input.bracket(opener, true).unwrap();
            if !position.grouped() {
                input.bracket(EndGroup, true).unwrap();
            }
        }
    }
    let errors = [
        None,
        Some("nested --start-group"),
        Some("stray --end-group"),
        Some("nested --start-lib"),
        Some("may not nest --start-lib in --start-group"),
        Some("stray --end-lib"),
    ];
    let prior = errors[kani::any_where(|i: &usize| *i < errors.len())];
    input.lld_bracket_error = prior;
    check(&input, position, ordinal, prior);

    let token = match kani::any::<(bool, bool)>() {
        (false, false) => StartGroup,
        (false, true) => EndGroup,
        (true, false) => StartLib,
        (true, true) => EndLib,
    };
    let (next, error) = position.step(token);
    let allocates = !position.grouped() && next.grouped();
    kani::assume(!allocates || ordinal < u32::MAX);
    assert!(input.bracket(token, true).is_ok());
    check(&input, next, ordinal + u32::from(allocates), prior.or(error));
    kani::cover!(prior.is_none() && error.is_none() && next.lazy() && !next.grouped(), "a lazy file outside a group");
    kani::cover!(
        prior.is_none() && error.is_none() && position.lazy() && allocates,
        "an ungrouped lazy file can rejoin a group"
    );
}

#[kani::proof]
fn gnu_input_group_step() {
    let mut input = InputState::default();
    let (open, lazy, depth, groups): (bool, bool, u32, u32) = kani::any();
    kani::assume(depth == 0 || groups > 0);
    // The next depth and ID must fit in the parser's u32 representation.
    kani::assume(!open || depth < u32::MAX && (depth != 0 || groups < u32::MAX));
    if groups > 0 {
        input.groups = groups - 1;
        input.bracket(StartGroup, false).unwrap();
    }
    input.group_depth = depth;
    input.lazy_objects = lazy;
    let result = input.bracket(if open { StartGroup } else { EndGroup }, false);
    let expected_depth = if open { depth + 1 } else { depth.saturating_sub(1) };
    let expected_id = groups + u32::from(open && depth == 0);
    assert_eq!(result.is_ok(), open || depth != 0);
    assert_eq!(input.group_depth, expected_depth);
    assert_eq!(input.groups, expected_id);
    let file = input.input(InputKind::File("member.o".into()), true);
    assert_eq!(file.lazy, lazy);
    assert_eq!(file.group, if lazy || expected_depth > 0 { expected_id } else { 0 });
}
