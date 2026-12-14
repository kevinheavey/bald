use super::{Field, Ordinal, check_ordinals, containing, subtractor};
use bald_macho_types::{CPU_TYPE_ARM64, CPU_TYPE_X86_64, RelocationInfo};

const LIMIT: usize = (1 << 24) - 1;

// A post-split object has one-based section numbers. A frame can refer
// to any of its sections, even if all input section numbers had fitted.
// Check the gate and the constructor separately, including invalid indices.
#[kani::proof]
fn post_split_count_and_every_section_fit_the_ordinal_field() {
    let (count, index): (usize, usize) = kani::any();
    let accepted = check_ordinals(count).is_ok();
    assert!(accepted == (count <= LIMIT));
    let ordinal = Ordinal::section(index);
    let exact = index as u128 + 1;
    assert!(ordinal.is_some() == (exact <= LIMIT as u128));
    if accepted && index < count {
        assert!(ordinal.is_some());
    }
    if let Some(n) = ordinal {
        assert_eq!(u128::from(n.0), exact);
    }
    kani::cover!(accepted && count == LIMIT && index == LIMIT - 1, "last section is representable");
    kani::cover!(!accepted && count == LIMIT + 1 && index == LIMIT, "first collision with r_pcrel");
    kani::cover!(!accepted && index == usize::MAX, "index increment would wrap");
}

// Decode the three symbol bytes separately. The last byte contains
// r_type, r_extern, r_length and r_pcrel, in that order from the MSB.
fn inspect(reloc: &RelocationInfo, at: i32, index: usize, flags: u8) {
    let [a, b, c, high] = reloc.r_info.to_le_bytes();
    let decoded = usize::from(a) + usize::from(b) * 256 + usize::from(c) * 65536;
    assert_eq!(decoded, index + 1);
    assert_eq!(high, flags);
    assert_eq!(reloc.r_address, at);
}

// Two arbitrary disjoint, nonempty ranges after splitting, potentially
// adjacent. Their address order need not match the section order. The
// caller has supplied the resolved PC-relative target and field address.
#[kani::proof]
#[kani::unwind(4)]
fn frame_pair_names_the_containing_atom_and_preserves_flags() {
    let (base, left_end, right, end, target): (u64, u64, u64, u64, u64) = kani::any();
    kani::assume(base < left_end && left_end <= right && right < end);
    let (owner, a, b): (usize, usize, usize) = kani::any();
    kani::assume(owner < LIMIT && a < LIMIT && b < LIMIT);
    kani::assume(owner != a && owner != b && a != b);
    let encoding: u8 = kani::any();
    let field = Field::decode(encoding);
    let width = match encoding % 16 {
        0 | 4 | 12 => 8,
        3 | 11 => 4,
        _ => 0,
    };
    assert!(field.is_some() == (width > 0));
    let Some(field) = field else { return };
    let at = kani::any_where(|at: &i32| *at >= 0);
    let x86: bool = kani::any();
    let cpu = if x86 { CPU_TYPE_X86_64 } else { CPU_TYPE_ARM64 };
    let ranges = [(base, left_end, Ordinal::section(a).unwrap()), (right, end, Ordinal::section(b).unwrap())];
    let selected = containing(&ranges, target);
    let pair = selected.map(|ordinal| field.pair(at, subtractor(cpu), Ordinal::section(owner).unwrap(), ordinal));
    let expected = if (base..left_end).contains(&target) {
        Some(a)
    } else if (right..end).contains(&target) {
        Some(b)
    } else {
        None
    };
    assert_eq!(pair.is_some(), expected.is_some());
    if let Some(index) = expected {
        let pairs = pair.unwrap();
        let length = if width == 8 { 6 } else { 4 };
        inspect(&pairs[0], at, owner, if x86 { 0x50 + length } else { 0x10 + length });
        inspect(&pairs[1], at, index, length);
        kani::cover!(x86 && width == 4 && index == LIMIT - 1, "highest target in a narrow pair");
        kani::cover!(!x86 && width == 8 && owner == LIMIT - 1, "highest frame in a wide pair");
        kani::cover!(target == left_end && left_end == right && b < a, "split point goes to second atom");
        kani::cover!(target == left_end - 1, "last byte in the first atom");
    } else {
        kani::cover!(target == left_end && left_end < right, "gap after the first atom");
        kani::cover!(target == end, "exclusive end of the final atom");
    }
}
