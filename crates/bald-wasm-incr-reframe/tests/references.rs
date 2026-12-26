use bald_wasm_incr_reframe::{
    Bodies, Body, BodyOffset, CodeOffset, Field, Fields, Layout, NewOffset, OldBody, OldField, OldOffset, Section, Span,
};
use bald_wasm_incr_state::offsets::Reference;

fn sample() -> Layout {
    let code = Section {
        old: Span { start: OldOffset(10), payload: OldOffset(16), end: OldOffset(128) },
        new: Span { start: NewOffset(10), payload: NewOffset(16), end: NewOffset(164) },
        code: true,
    };
    let data = Section {
        old: Span { start: OldOffset(128), payload: OldOffset(134), end: OldOffset(1 << 20) },
        new: Span { start: NewOffset(164), payload: NewOffset(170), end: NewOffset((1 << 20) + 36) },
        code: false,
    };
    let bodies = Bodies::from([
        (OldBody(24), Body { offset: CodeOffset(8), size: 96, old_span: 60 }),
        (OldBody(90), Body { offset: CodeOffset(110), size: 32, old_span: 32 }),
    ]);
    let fields = Fields::from([(OldField(36), Field { body: OldBody(24), offset: BodyOffset(16) })]);
    Layout { sections: vec![code, data], bodies, fields, code_base: 16 }
}

fn field(at: u64, body: u64, delta: i64, width: u64) -> Reference {
    Reference::from_words([at, body, 15, delta as u64, width]).unwrap()
}

#[test]
fn batches_match_individual_lookups_and_writes() {
    let layout = sample();
    let mut references = vec![
        field(36, 24, 0, 4),
        field(u64::MAX, 90, 2, 0),
        field(151, 90, -11, 8),
        field(173, 90, 0, 4),
        field(95, 24, 1, 8),
        field(191, 24, 1, 8),
        field(205, 24, 1, 4),
        field(219, 24, 4, 4),
    ];
    // Both sparse and dense debug addresses and both sides of page boundaries.
    for i in 0..50_000 {
        references.push(field(
            256 + 16 * i,
            if i % 23 < 11 { 24 } else { 90 },
            i as i64,
            if i % 2 == 0 { 4 } else { 8 },
        ));
    }
    let mut output = vec![0x55; (1 << 20) + 36];
    let (mut expected, mut bytes) = (references.clone(), output.clone());
    for r in &mut expected {
        let body = layout.offset(OldOffset(r.body)).unwrap().0;
        if let Some(f) = r.patch_field() {
            *f.at = layout.offset(OldOffset(*f.at)).unwrap().0;
            let at = *f.at as usize;
            let value = f.value(body, layout.code_base).unwrap();
            bytes[at..at + value.len()].copy_from_slice(&value);
        }
        r.body = body;
    }
    layout.patch_offsets(&mut output, &mut references).unwrap();
    assert!(references == expected);
    assert!(output == bytes);
}

#[test]
fn invalid_addresses_or_values_are_not_truncated() {
    let layout = sample();
    for invalid in [
        field(0, 24, 0, 4),
        field(129, 24, 0, 4),
        field(1 << 20, 24, 0, 4),
        field(u64::MAX - 4, 24, 0, 4),
        field(196, 24, 0, 8),
        field(136, 88, 0, 4),
        field(136, 24, i64::MAX, 4),
        field(136, 24, -9, 8),
        field(u64::MAX, u64::MAX, 0, 0),
    ] {
        let mut output = vec![0x55; 236];
        assert!(layout.patch_offsets(&mut output, &mut [invalid]).is_err());
        assert_eq!(output, vec![0x55; 236]);
    }
}
