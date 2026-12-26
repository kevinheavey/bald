use bald_wasm_binary::binary::{name, section, uint};
use bald_wasm_incr_reframe::{Bodies, Fields, Layout, OldOffset, rebuild, rebuild_owned};
use bald_wasm_options::Options;

fn code(length: usize) -> Vec<u8> {
    let mut payload = vec![1];
    uint(&mut payload, length as u32);
    payload.push(0);
    payload.resize(payload.len() + length - 2, 1);
    payload.push(11);
    payload
}

fn image(length: usize, room: bool) -> Vec<u8> {
    let mut bytes = b"\0asm\x01\0\0\0".to_vec();
    section(&mut bytes, 10, &code(length));
    let mut custom = Vec::new();
    name(&mut custom, ".debug_info");
    custom.extend((0..256).map(|i| i as u8));
    section(&mut bytes, 0, &custom);
    if room { bald_wasm_room::reserve(&bytes).unwrap() } else { bytes }
}

fn describe(layout: &Layout) -> Vec<[u64; 7]> {
    layout
        .sections
        .iter()
        .map(|s| {
            [
                s.old.start.0,
                s.old.payload.0,
                s.old.end.0,
                s.new.start.0,
                s.new.payload.0,
                s.new.end.0,
                u64::from(s.code),
            ]
        })
        .collect()
}

#[test]
fn the_reserved_span_matches_a_whole_rebuild_for_growth_and_shrinkage() {
    let opts = Options { incremental: true, ..Default::default() };
    assert!(opts.reserves_room());
    for (before, after) in [(12, 12), (12, 270), (270, 12), (125, 128), (12, 80_000), (90_000, 12)] {
        for room in [true, false] {
            let bytes = image(before, room);
            let code = code(after);
            let (expected, base) = rebuild(&bytes, &code, Bodies::new(), Fields::new(), &opts, &[]).unwrap();
            let reused = room && expected.len() == bytes.len();
            let address = bytes.as_ptr();
            let (updated, layout) = rebuild_owned(bytes, &code, Bodies::new(), Fields::new(), &opts, &[]).unwrap();
            if reused {
                assert_eq!(updated.as_ptr(), address);
            }
            assert!(updated == expected);
            assert_eq!(layout.code_base, base.code_base);
            assert_eq!(describe(&layout), describe(&base));
            for s in &base.sections {
                for at in [s.old.start.0, s.old.payload.0, s.old.end.0 - 1] {
                    assert_eq!(layout.offset(OldOffset(at)), base.offset(OldOffset(at)));
                }
            }
        }
    }
}

#[test]
fn a_relocation_table_still_goes_through_the_checked_reader() {
    let mut bytes = image(12, true);
    let mut custom = Vec::new();
    name(&mut custom, "reloc.CODE");
    custom.push(255);
    section(&mut bytes, 0, &custom);
    let opts = Options { incremental: true, ..Default::default() };
    assert!(rebuild_owned(bytes, &code(17), Bodies::new(), Fields::new(), &opts, &[]).is_err());
}
