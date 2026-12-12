use super::{CompactTarget, TargetContext, h, targets_equal};
use bald_icf_types::{CandidateId, Target};

// The selected inputs all fit inline. Even touching the shared pool
// would fail these checks.
#[allow(dead_code, reason = "used by kani::stub")]
fn no_store(_: &TargetContext, _: Target) -> CompactTarget {
    panic!("inline targets must not need the wide pool");
}

#[allow(dead_code, reason = "used by kani::stub")]
fn no_lookup(_: &TargetContext, _: u64) -> Target {
    panic!("inline targets must not consult the wide pool");
}

fn target() -> Target {
    let (kind, id, offset): (u8, u32, u64) = kani::any();
    match kind {
        0 => Target::Cand(CandidateId::from_usize_unchecked((id & 1) as usize), offset),
        1 => Target::Absolute(offset, (kani::any::<i64>() >> 4) as u64),
        2 => Target::Global(id, offset),
        3 => Target::Section(bald_input_types::InputSectionId::from_u32(id >> 4, kani::any()), offset),
        4 => Target::Indirect(
            bald_input_types::InputSymbolId::from_usize_unchecked((id >> 4) as usize, kani::any::<u32>() as usize),
            offset,
        ),
        5 => Target::Merge(u64::from(id), offset, (kani::any::<i64>() >> 36) as u64),
        6 => Target::UnmappedMerge(
            bald_input_types::InputSectionId::from_u32(if id & 2 == 0 { 0 } else { 2 }, id & 1),
            offset,
            (kani::any::<i64>() >> 36) as u64,
        ),
        _ => Target::Lsda(offset),
    }
}

#[kani::proof]
#[kani::stub(TargetContext::store, no_store)]
#[kani::stub(TargetContext::wide_identity, no_lookup)]
#[kani::unwind(5)]
fn refinement_uses_semantic_identity() {
    let context = TargetContext::new([2, 0, 2]).unwrap();
    let (left, right) = (target(), target());
    let (a, b) = (CompactTarget::from_view(left, &context), CompactTarget::from_view(right, &context));
    let coarse = targets_equal(&[0, 0], &a, &b, &context);
    let classes: [u32; 2] = kani::any();
    let refined = targets_equal(&classes, &a, &b, &context);
    match (left, right) {
        (Target::Cand(x, p), Target::Cand(y, q)) => {
            assert_eq!(coarse, p == q);
            let together = x == y || classes[0] == classes[1];
            assert_eq!(refined, together && p == q);
            kani::cover!(coarse && !refined, "refinement separates matching offsets");
            kani::cover!(together && p != q, "offset mismatch in one class");
        }
        _ => {
            assert_eq!(coarse, left == right);
            assert!(refined == (left == right));
            kani::cover!(refined && matches!(left, Target::UnmappedMerge(..)), "matching ordinal across a file gap");
            kani::cover!(
                !refined && matches!(left, Target::Section(..)) && matches!(right, Target::Indirect(..)),
                "different tags"
            );
            kani::cover!(matches!(left, Target::Cand(..)) && matches!(right, Target::Global(..)), "mixed");
            kani::cover!(refined && matches!(left, Target::Absolute(..)), "matching absolute payloads");
        }
    }
}

#[kani::proof]
#[kani::stub(TargetContext::store, no_store)]
#[kani::stub(TargetContext::wide_identity, no_lookup)]
#[kani::unwind(3)]
fn colliding_inline_seeds_still_compare_full_payloads() {
    let context = TargetContext::new([]).unwrap();
    // Both addends fit the signed inline field. The outer hash sees the
    // same XOR input for every choice of the low byte.
    let x = u64::from(kani::any::<u8>());
    let y = x ^ h(2, 0) ^ h(2, 38);
    let a = CompactTarget::from_view(Target::Absolute(0, x), &context);
    let b = CompactTarget::from_view(Target::Absolute(38, y), &context);
    assert_eq!(a.seed(&context), b.seed(&context));
    assert!(!targets_equal(&[], &a, &b, &context));
    kani::cover!(x != y, "distinct payloads with equal seed");
}

// The same mathematical target can be stored at two different pool indices.
// Pick any full pair of values beyond the signed inline addend range.
#[kani::proof]
#[kani::unwind(3)]
fn separate_wide_slots_compare_the_original_values() {
    let context = TargetContext::new([]).unwrap();
    let wide = || {
        let n: i64 = kani::any();
        kani::assume(!(-(1i64 << 59)..(1i64 << 59)).contains(&n));
        Target::Absolute(kani::any(), n as u64)
    };
    let (left, right) = (wide(), wide());
    let a = CompactTarget::from_view(left, &context);
    let b = CompactTarget::from_view(right, &context);
    let same = targets_equal(&[], &a, &b, &context);
    assert!(same == (left == right));
    kani::cover!(same, "equal wide payloads at distinct indices");
    kani::cover!(!same, "different wide payloads");
}
