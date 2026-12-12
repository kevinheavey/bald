use bald_wasm_incr_reframe::{
    Bodies, Body, BodyOffset, CodeOffset, Field, Fields, Layout, NewOffset, OldBody, OldField, OldOffset, Section,
    Span, rebuild,
};
use bald_wasm_options::Options;

fn linear(layout: &Layout, at: u64) -> Option<u64> {
    let section = layout.sections.iter().find(|s| s.old.start.0 <= at && at < s.old.end.0)?;
    if at == section.old.start.0 {
        return Some(section.new.start.0);
    }
    if !section.code {
        return section.new.payload.0.checked_add(at.checked_sub(section.old.payload.0)?);
    }
    if let Some(field) = layout.fields.get(&OldField(at)) {
        return layout.code_base.checked_add(layout.bodies.get(&field.body)?.offset.0)?.checked_add(field.offset.0);
    }
    let (&OldBody(body), place) = layout.bodies.range(..=OldBody(at)).next_back()?;
    (at - body < place.old_span).then(|| layout.code_base + place.offset.0 + at - body)
}

#[test]
fn offset_search_preserves_headers_gaps_bodies_fields_and_half_open_bounds() {
    for count in [0, 1, 8, 16, 17, 32, 33, 64, 257, 1024] {
        let mut layout =
            Layout { sections: Vec::new(), bodies: Bodies::new(), fields: Fields::new(), code_base: 1 << 24 };
        let mut start = 64;
        let mut queries = vec![0, 1, 63, u64::MAX];
        for i in 0..count {
            let size = 40 + i as u64 % 7;
            let payload = start + 3;
            let code = i % 3 == 1;
            layout.sections.push(Section {
                old: Span { start: OldOffset(start), payload: OldOffset(payload), end: OldOffset(start + size) },
                new: Span {
                    start: NewOffset(start + 1000),
                    payload: NewOffset(payload + 1001),
                    end: NewOffset(start + size + 1001),
                },
                code,
            });
            if code {
                layout
                    .bodies
                    .insert(OldBody(payload), Body { offset: CodeOffset(i as u64 * 100), size: 10, old_span: 8 });
                layout.bodies.insert(
                    OldBody(payload + 24),
                    Body { offset: CodeOffset(i as u64 * 100 + 40), size: 10, old_span: 8 },
                );
                layout.fields.insert(OldField(payload + 2), Field { body: OldBody(payload), offset: BodyOffset(5) });
                layout.fields.insert(OldField(payload + 18), Field { body: OldBody(u64::MAX), offset: BodyOffset(0) });
            }
            queries.extend(start - 1..=start + size + 1);
            start += size + i as u64 % 3;
        }
        for at in queries {
            assert_eq!(layout.offset(OldOffset(at)).map(|n| n.0), linear(&layout, at), "count={count} at={at}");
        }
    }
}

#[test]
fn rebuilding_many_custom_sections_keeps_the_search_order_invariant() {
    use bald_wasm_binary::binary::{name, section};
    let mut image = b"\0asm\x01\0\0\0".to_vec();
    for i in 0..65 {
        if i == 32 {
            section(&mut image, 10, &[0]);
        }
        let mut custom = Vec::new();
        name(&mut custom, &format!("custom_{i}"));
        custom.extend([0xff, 0, i]);
        section(&mut image, 0, &custom);
    }
    let (output, layout) = rebuild(&image, &[0], Bodies::new(), Fields::new(), &Options::default(), &[]).unwrap();
    assert_eq!(output, image);
    assert_eq!(layout.sections.len(), 66);
    assert!(layout.sections.windows(2).all(|s| s[0].old.end.0 <= s[1].old.start.0));
    for at in 0..=image.len() as u64 {
        assert_eq!(layout.offset(OldOffset(at)).map(|n| n.0), linear(&layout, at), "at={at}");
    }
}
