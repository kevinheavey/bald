// One cached custom or ordinary data section. Identity transport models
// the serde round trip. Names are interned and each link has one part.
type String = &'static str;
type AtomId = u32;
type Vec<T> = [T; 1];
include!("archive.rs");

#[kani::proof]
#[kani::unwind(16)]
fn reused_section_reports_its_fresh_size() {
    let content: u64 = kani::any();
    let room: u64 = kani::any();
    kani::assume(room <= u64::MAX - content);
    let custom: bool = kani::any();
    let zero: bool = kani::any();
    let section = |part| OutSec {
        segname: if custom || zero { "__DATA" } else { "__DATA_CONST" },
        sectname: if custom {
            "__target"
        } else if zero {
            "__bss"
        } else {
            "__data"
        },
        flags: u32::from(zero),
        align_pow2: 3,
        size: content,
        addr: 0,
        offset: 0,
        zerofill: zero,
        reserved1: 0,
        reserved2: 0,
        parts: [(part, 0)],
        private_tail: 0,
    };
    let fresh = Box::leak(Box::new(section(0)));
    reserve_room(fresh, room);
    let expected = if custom { content } else { content + room };
    assert!(reported(fresh) == expected);

    let saved = Section::of(fresh);
    let mut current = section(1);
    saved.apply(&mut current);
    assert!(current.parts == [(1, 0)]);
    assert!(current.size == content + room);
    let visible = reported(&current);
    assert!(visible == expected);
    assert!(current.private_tail == fresh.private_tail);

    kani::cover!(custom && zero && room > 0, "reserved zerofill");
    kani::cover!(custom && !zero && room > 0 && content > 0, "reserved file content");
    kani::cover!(custom && content == 0 && room > 0, "entirely private");
    kani::cover!(custom && room == 0 && content == u64::MAX, "no reserve");
    kani::cover!(!custom && room > 0, "ordinary section");
}
