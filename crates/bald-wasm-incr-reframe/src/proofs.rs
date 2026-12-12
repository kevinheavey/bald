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

// Arbitrary ordered disjoint source intervals, including adjacent and
// empty spans. Observe identity directly rather than via the destination.
#[kani::proof]
#[kani::unwind(5)]
fn partition_selects_the_first_containing_span() {
    let a: [u64; 8] = kani::any();
    for i in 0..4 {
        kani::assume(a[2 * i] <= a[2 * i + 1]);
        if i != 0 {
            kani::assume(a[2 * i - 1] <= a[2 * i]);
        }
    }
    let sections = [0, 1, 2, 3].map(|i| Section {
        old: Span { start: OldOffset(a[2 * i]), payload: OldOffset(a[2 * i]), end: OldOffset(a[2 * i + 1]) },
        new: Span { start: NewOffset(i as u64), payload: NewOffset(i as u64), end: NewOffset(i as u64 + 1) },
        code: false,
    });
    let x: u64 = kani::any();
    let expected = (0..4).find(|&i| a[2 * i] <= x && x < a[2 * i + 1]);
    let selected = super::large_section(&sections, OldOffset(x)).map(|s| s.new.start.0 as usize);
    assert!(selected == expected);
    kani::cover!(a[3] == x && a[4] == x && selected == Some(2), "adjacent spans");
    kani::cover!(a[2] == a[3] && x == a[2] && selected.is_none(), "empty interval");
}

// Materialize the fixed skeleton at compile time, giving each side of
// the cutover a concrete length. The stride oracle needs no section data.
const fn section(i: u64) -> Section {
    let start = i * 8;
    let dest = i * 12 + 9;
    Section {
        old: Span { start: OldOffset(start), payload: OldOffset(start + 2), end: OldOffset(start + 6) },
        new: Span { start: NewOffset(dest), payload: NewOffset(dest + 3), end: NewOffset(dest + 7) },
        code: false,
    }
}
const SKELETON: [Section; 33] = {
    let mut sections = [const { section(0) }; 33];
    let mut i = 1;
    while i < 33 {
        sections[i] = section(i as u64);
        i += 1;
    }
    sections
};

#[kani::proof]
#[kani::unwind(35)]
#[kani::stub(super::Layout::field, field)]
#[kani::stub(super::Layout::body, body)]
#[kani::stub(super::Layout::preceding, preceding)]
fn offset_agrees_with_fixed_stride_at_the_cutover() {
    let long: bool = kani::any();
    let boundary = 124 + u64::from(kani::any::<u8>() % 5);
    let x: u64 = kani::any();
    let actual = if long { check_cutover::<33>(boundary, x) } else { check_cutover::<32>(boundary, x) };
    kani::cover!(!long && x == 250 && actual.is_some(), "last payload in short layout");
    kani::cover!(long && x == 258 && actual.is_some(), "last payload in large layout");
    kani::cover!(long && x == boundary - 1 && actual.is_some(), "last byte before seam");
    kani::cover!(long && x == boundary && actual.is_none(), "exclusive end followed by a gap");
    kani::cover!(long && x == boundary && actual.is_some(), "adjacent section takes the end");
}

fn check_cutover<const N: usize>(boundary: u64, x: u64) -> Option<NewOffset> {
    let mut sections = Vec::from(SKELETON);
    sections.truncate(N);
    sections[15].old.end = OldOffset(boundary);
    sections[15].new.end = NewOffset(190 + boundary - 120);
    let ordinal = x / 8;
    let delta = x % 8;
    let len = if ordinal == 15 { boundary - 120 } else { 6 };
    let expected = if ordinal >= N as u64 || delta >= len || delta == 1 {
        None
    } else {
        Some(NewOffset(ordinal * 12 + 9 + delta + u64::from(delta != 0)))
    };
    let layout = Layout { sections, bodies: Default::default(), fields: Default::default(), code_base: 0 };
    let actual = layout.offset(OldOffset(x));
    assert!(actual == expected);
    std::mem::forget(layout);
    actual
}
