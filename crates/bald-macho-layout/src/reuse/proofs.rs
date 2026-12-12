use super::{OutSec, Plan, Section, Segment};
use bald_macho_ids::AtomId;

fn section() -> OutSec {
    let size = kani::any();
    let private_tail = kani::any();
    kani::assume(private_tail <= size);
    OutSec {
        segname: String::new(),
        sectname: String::new(),
        flags: kani::any(),
        align_pow2: kani::any(),
        extent: bald_macho_core::SectionExtent::checked(size, private_tail).unwrap(),
        addr: kani::any(),
        offset: kani::any(),
        zerofill: kani::any(),
        reserved1: kani::any(),
        reserved2: kani::any(),
        parts: Vec::new(),
    }
}

// Model a lossless transport of the borrowed record into the owned
// record. The JSON codec itself is outside this proof.
fn saved(s: &OutSec) -> Section {
    let Section { segment, name, flags, align, size, private_tail, addr, offset, zerofill, reserved1, reserved2 } =
        Section::of(s);
    Section {
        segment: segment.to_owned(),
        name: name.to_owned(),
        flags,
        align,
        size,
        private_tail,
        addr,
        offset,
        zerofill,
        reserved1,
        reserved2,
    }
}

#[kani::proof]
#[kani::unwind(4)]
fn restoring_geometry_preserves_visible_extent_and_current_parts() {
    let old = section();
    let mut current = section();
    let part = (AtomId::from_indices_unchecked(1, 2), kani::any());
    current.parts.push(part);
    saved(&old).apply(&mut current);
    assert_eq!(current.parts.len(), 1);
    assert_eq!(current.parts[0], part);
    assert_eq!(current.extent, old.extent);
    assert_eq!(current.extent.visible(), old.extent.visible());
    assert_eq!((current.addr, current.offset, current.align_pow2), (old.addr, old.offset, old.align_pow2));
    assert_eq!(
        (current.flags, current.zerofill, current.reserved1, current.reserved2),
        (old.flags, old.zerofill, old.reserved1, old.reserved2)
    );
    kani::cover!(current.extent.parts() == (0x4008, 0x4000), "eight reported bytes with a private growth reserve");
}

#[kani::proof]
#[kani::unwind(4)]
fn stale_indices_or_invalid_reserves_reject_the_plan_before_mutating_any_section() {
    let (text, data, member): (usize, usize, usize) = kani::any();
    // The wire format can represent reserves that an OutSec cannot.
    let mut a = saved(&section());
    let mut b = saved(&section());
    a.name = "x".into();
    a.private_tail = kani::any();
    b.private_tail = kani::any();
    let valid_extents = a.private_tail <= a.size && b.private_tail <= b.size;
    let valid_indices = text < 2 && data < 2 && member < 2;
    let i = usize::from(kani::any::<bool>());
    let s = if i == 0 { &a } else { &b };
    let expected = (s.size, s.private_tail, s.offset, s.addr, s.flags, s.align, s.zerofill, s.reserved1, s.reserved2);
    kani::cover!(
        valid_indices && a.private_tail <= a.size && b.private_tail > b.size && i == 0,
        "the second reserve alone prevents restoring the first section"
    );
    let plan = Plan {
        sections: vec![a, b],
        text: vec![text],
        data: vec![data],
        install: String::new(),
        commands: 0,
        arm64e: false,
        chained: false,
        text_vm: 0,
        text_file: 0,
        data_vm: 0,
        data_size: 0,
        data_file: 0,
        segments: vec![Segment {
            name: String::new(),
            vmaddr: 0,
            vmsize: 0,
            fileoff: 0,
            filesize: 0,
            maxprot: 0,
            initprot: 0,
            flags: 0,
            members: vec![member],
        }],
        linkedit: 0,
    };
    let mut current = [section(), section()];
    let geometry = |s: &OutSec| {
        (
            s.extent.allocated(),
            s.extent.parts().1,
            s.offset,
            s.addr,
            s.flags,
            s.align_pow2,
            s.zerofill,
            s.reserved1,
            s.reserved2,
        )
    };
    let before = geometry(&current[i]);
    let result = plan.apply(&mut current);
    assert_eq!(result.is_some(), valid_extents && valid_indices);
    if let Some(layout) = result {
        assert_eq!(layout.text_out[0].index(), text);
        assert_eq!(layout.data_out[0].index(), data);
        assert_eq!(layout.data_segs[0].members[0].index(), member);
        assert_eq!(geometry(&current[i]), expected);
    } else {
        assert_eq!(geometry(&current[i]), before);
        assert!(current[0].sectname.is_empty());
    }
    kani::cover!(valid_extents && text == 0 && data == 1 && member == 2, "only the segment has a stale section index");
}
