use super::{Body, BodyOffset, CodeOffset, Field, Layout, NewOffset, OldBody, OldField, OldOffset, Section, Span};

// Model only ordered map access for this layout. The offset computation
// still selects the section, checks gaps and decides which mapping wins.
const FIRST: Body = Body { offset: CodeOffset(0), size: 8, old_span: 6 };
const SECOND: Body = Body { offset: CodeOffset(16), size: 8, old_span: 7 };

#[allow(dead_code, reason = "called through kani::stub")]
fn field(_: &Layout, key: OldField) -> Option<&Field> {
    (key == OldField(26)).then_some(&Field { body: OldBody(25), offset: BodyOffset(4) })
}

#[allow(dead_code, reason = "called through kani::stub")]
fn body(_: &Layout, key: OldBody) -> Option<&Body> {
    match key.0 {
        15 => Some(&FIRST),
        25 => Some(&SECOND),
        _ => None,
    }
}

#[allow(dead_code, reason = "called through kani::stub")]
fn preceding(_: &Layout, key: OldBody) -> Option<(&OldBody, &Body)> {
    match key.0 {
        0..15 => None,
        15..25 => Some((&OldBody(15), &FIRST)),
        _ => Some((&OldBody(25), &SECOND)),
    }
}

#[kani::proof]
#[kani::unwind(4)]
#[kani::stub(super::Layout::field, field)]
#[kani::stub(super::Layout::body, body)]
#[kani::stub(super::Layout::preceding, preceding)]
fn offsets_obey_section_field_and_body_precedence() {
    let layout = Layout {
        sections: vec![
            Section {
                old: Span { start: OldOffset(1), payload: OldOffset(3), end: OldOffset(8) },
                new: Span { start: NewOffset(30), payload: NewOffset(33), end: NewOffset(38) },
                code: false,
            },
            Section {
                old: Span { start: OldOffset(10), payload: OldOffset(13), end: OldOffset(40) },
                new: Span { start: NewOffset(50), payload: NewOffset(52), end: NewOffset(112) },
                code: true,
            },
        ],
        fields: Default::default(),
        bodies: Default::default(),
        code_base: 60,
    };
    let at: u64 = kani::any();
    let expected = match at {
        1 => Some(30),
        3..=7 => Some(at + 30),
        10 => Some(50),
        26 => Some(80),
        15..=20 => Some(at + 45),
        25..=31 => Some(at + 51),
        _ => None,
    };
    assert_eq!(layout.offset(OldOffset(at)).map(|x| x.0), expected);
    kani::cover!(at == 26, "explicit offset overrides body delta");
    kani::cover!(at == 21, "one past first body");
}
