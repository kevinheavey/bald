use super::{Demands, GlobalId, ImportFilter, ImportKind};

// The caller packs a u32 global and at most four kind bits. This includes
// the all-zero pair, but the empty-slot marker u64::MAX is unreachable.
#[kani::proof]
#[kani::unwind(4)]
fn enabling_clears_every_import_slot() {
    let mut filter = ImportFilter::off();
    assert!(!filter.on);
    let slot = usize::from(kani::any::<u8>() & 127);
    let key = kani::any::<u64>() >> 28;
    let other = kani::any::<u64>() >> 28;
    kani::assume(key != other);
    filter.enable();
    assert!(filter.on);
    assert!(!filter.seen_or_insert(slot, key));
    assert!(filter.seen_or_insert(slot, key));
    assert!(!filter.seen_or_insert(slot, other));
    assert!(!filter.seen_or_insert(slot, key));
    filter.enable();
    assert!(!filter.seen_or_insert(slot, key));
    kani::cover!(key == 0 && slot == 0, "zero pair is a real demand");
    kani::cover!(key == (1 << 36) - 1 && slot == 127, "last slot is initialized");
}

// Both pairs in each branch hash to one slot (0 or 80). A collision
// evicts the prior pair, so only consecutive repeats may be suppressed.
#[kani::proof]
#[kani::unwind(6)]
fn colliding_imports_reach_the_demand_list() {
    let high: bool = kani::any();
    let (a, b) = if high {
        ((GlobalId::from_u32(u32::MAX), ImportKind::PltAddress), (GlobalId::from_u32(2), ImportKind::Tls))
    } else {
        ((GlobalId::from_u32(0), ImportKind::WeakCodeZero), (GlobalId::from_u32(5), ImportKind::PltAddress))
    };
    let mut demands = Demands::new();
    demands.import(a.0, a.1);
    demands.filter_imports();
    let mut previous = None;
    let mut count = 1;
    for right in kani::any::<[bool; 4]>() {
        let pair = if right { b } else { a };
        demands.import(pair.0, pair.1);
        if previous != Some(right) {
            count += 1;
        }
        assert!(demands.imports.len() == count);
        assert!(demands.imports[count - 1] == pair);
        previous = Some(right);
    }
    assert!(demands.imports[0] == a);
    kani::cover!(high && count == 5, "every enabled call evicts");
    kani::cover!(!high && count == 2 && previous == Some(false), "disabled call cannot suppress first demand");
}
