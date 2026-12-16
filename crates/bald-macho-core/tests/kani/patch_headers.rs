// The single section is a custom array, already matched by name.
mod bald_macho_core {
    pub(super) use crate::SectionExtent;
    pub(super) fn section_policy(_: &u8, _: &u8, _: u32) -> bald_macho_types::SectionPolicy {
        bald_macho_types::SectionPolicy::Exact
    }
}
use bald_binary_read::read_u32_le;
type String = &'static str;

// One exact custom section, after placement has chosen its new cursor.
// The image holds the previous visible size and an unchanged alignment.
struct Section {
    segname: u8,
    sectname: u8,
    size: u64,
}
struct Out {
    segname: u8,
    sectname: u8,
    extent: crate::SectionExtent,
    flags: u32,
    align_pow2: u32,
}
struct Mini {
    out_secs: [Out; 1],
    alignments_changed: bool,
}
struct Segment {
    command: usize,
}
struct OutputImage {
    segments: [Segment; 1],
    sections: [Section; 1],
    head: [u8; 152],
}
struct Relocated {
    writes: Sink,
}
struct Sink(Option<(u64, Vec<u8>)>);
impl Sink {
    fn push(&mut self, record: (u64, Vec<u8>)) {
        assert!(self.0.replace(record).is_none());
    }
}

include!("../../../bald-macho-incr-place/src/place/extent.rs");
include!("../../../bald-macho-incr-body/src/headers.rs");

#[kani::proof]
#[kani::unwind(3)]
fn custom_array_repair_publishes_the_cursor_without_private_room() {
    let (allocation, previous, cursor): (u64, u64, u64) = kani::any();
    kani::assume(previous <= allocation);
    // A -sectcreate section is bounded at its content size. Its atoms
    // account for zero bytes even though the image advertises the whole
    // allocation. An ordinary array advertises its previous cursor.
    let created = previous == 0 && allocation != 0;
    let old = if created { allocation } else { previous };
    let other_changed: bool = kani::any();
    let mut changed = other_changed;
    let mut extent = crate::SectionExtent::from(allocation);
    let valid = update_exact_extent(&mut extent, previous, cursor, &mut changed);
    if created {
        assert!(valid.is_ok() == (cursor == 0));
    } else {
        assert!(valid.is_ok() == (cursor <= allocation));
    }
    kani::cover!(created && cursor != 0 && cursor <= allocation && valid.is_err(), "object adds to created section");
    kani::cover!(!created && valid.is_err(), "outside allocation");
    if valid.is_err() {
        return;
    }
    assert!(extent.allocated() == allocation);
    assert!(changed == (other_changed || previous != cursor));

    let section = Section { segname: 1, sectname: 2, size: old };
    let out = Out { segname: section.segname, sectname: section.sectname, extent, flags: 0, align_pow2: 3 };
    let mini = Mini { out_secs: [out], alignments_changed: changed };
    let mut head = [0; 152];
    head[64] = 1;
    head[72 + 52] = 3;
    let image = OutputImage { segments: [Segment { command: 0 }], sections: [section], head };
    let mut relocated = Relocated { writes: Sink(None) };
    assert!(repair_headers(&mini, &image, &mut relocated).is_ok());
    let visible = match relocated.writes.0.as_slice() {
        [] => old,
        [(at, bytes)] => {
            assert!(*at == 72 + 40);
            u64::from_le_bytes(bytes.as_slice().try_into().unwrap())
        }
        _ => unreachable!(),
    };
    if created {
        assert!(visible == allocation);
        assert!(extent.visible() == allocation);
        assert!(relocated.writes.0.is_none());
        kani::cover!(other_changed, "another header changes beside a created section");
        return;
    }
    assert!(visible == cursor);
    assert!(relocated.writes.0.is_none() == (old == cursor));
    assert!(extent.visible() == cursor);
    kani::cover!(old < cursor && cursor < allocation, "grow into reserve");
    kani::cover!(cursor == 0 && old > 0, "empty the array");
    kani::cover!(old < cursor && cursor == allocation, "consume all reserve");
    kani::cover!(old == cursor && changed && cursor < allocation, "another section changed");
    kani::cover!(!changed, "no repairs");
}
