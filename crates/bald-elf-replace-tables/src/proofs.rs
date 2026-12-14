use bald_elf_replace_elf::Section;
use bald_elf_replace_tls::Rebuilt;

// Inputs to the placement step are the maxima from template layout.
// Each ELF alignment can be any power of two including one for a missing class.
fn alignment() -> u64 {
    1u64 << (kani::any::<u8>() & 63)
}

#[kani::proof]
#[kani::unwind(7)]
fn tls_headers_track_each_class_after_rebuilding() {
    let (data, zero) = (alignment(), alignment());
    let template = Rebuilt {
        start: 0,
        initialized: kani::any(),
        zeroed: kani::any(),
        size: kani::any(),
        initialized_align: data,
        zeroed_align: zero,
        align: data.max(zero),
    };
    let lld: bool = kani::any();
    let fresh: bool = kani::any();
    let base = kani::any::<u64>() & !(template.align - 1);
    let placed = template.placed(base, lld);
    assert_eq!(placed.start, base);
    assert_eq!(placed.align, data.max(zero));
    assert_eq!(placed.size, template.size);
    assert_eq!(placed.initialized, template.initialized);
    assert_eq!(placed.zeroed, template.zeroed);
    let alignments = super::tls_alignments(fresh.then_some(placed));
    let data_index = usize::from(kani::any::<bool>());
    let zero_index = 1 - data_index;
    let has_data: bool = kani::any();
    let has_zero: bool = kani::any();
    // Place the observed header at any index among two independent
    // neighbors. A copy from either can change the probed byte.
    let raw: [u8; 64] = kani::any();
    let old = Section::read(&raw, 0).unwrap();
    let neighbor = || Section::read(&kani::any::<[u8; 64]>(), 0).unwrap();
    let (a, b) = (neighbor(), neighbor());
    let i = kani::any_where(|i: &usize| *i < 3);
    let mut sections = match i {
        0 => [old, a, b],
        1 => [a, old, b],
        _ => [a, b, old],
    };
    bald_elf_replace_headers::refresh_tls(&mut sections, alignments, |name| match name {
        b".tdata" => has_data.then_some(data_index),
        b".tbss" => has_zero.then_some(zero_index),
        _ => panic!("unexpected TLS section"),
    });
    let expected = if fresh && has_zero && i == zero_index {
        zero
    } else if fresh && has_data && i == data_index {
        if lld { data } else { data.max(zero) }
    } else {
        old.align
    };
    let bytes = sections[i].encode();
    let emitted = u64::from_le_bytes(bytes[48..56].try_into().unwrap());
    assert!(emitted == expected);
    let probe = kani::any_where(|p: &usize| *p < 64);
    if !(48..56).contains(&probe) {
        assert_eq!(bytes[probe], raw[probe]);
    }
    kani::cover!(
        fresh && !lld && zero > data && data > 1 && has_data && i == data_index && emitted != old.align,
        "GNU raises .tdata"
    );
    kani::cover!(
        fresh && lld && zero > data && data > 1 && has_data && i == data_index && emitted != old.align,
        "LLD keeps .tdata"
    );
    kani::cover!(
        fresh && data > zero && zero > 1 && has_zero && i == zero_index && emitted != old.align,
        ".tbss has weaker alignment"
    );
    kani::cover!(
        fresh && has_data && i == data_index && i == 1 && probe == 0 && bytes[0] != a.name as u8,
        "preserve a distinct .tdata name"
    );
    kani::cover!(fresh && !has_data && has_zero && data == 1, "zero-only image");
    kani::cover!(fresh && has_data && !has_zero && zero == 1, "initialized-only image");
    kani::cover!(!fresh && has_data && has_zero && old.align > 64, "no template update");
}

mod compact;
mod mixed;
