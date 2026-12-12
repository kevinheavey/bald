use bald_macho_incr_image::ranges::Ranges;
use bald_macho_incr_state::AtomState;
#[kani::proof]
#[kani::unwind(4)]
fn clearing_respects_sharing_and_new_writes() {
    let (addr, at, slot, x): (u64, u64, u64, u64) = kani::any();
    let shared = kani::any();
    let atom = AtomState { addr, slot, shared, pinned: false, size: 0, key: 0, out_sec: 0, section_attrs: 0 };
    let (starts, eligible): (bool, bool) = kani::any();
    let (lo, hi) = (10, 20);
    let covered = Ranges::new(&[(lo, hi)]);
    let mut hit = false;
    let result = super::clear_slot(
        &atom,
        &covered,
        |a| starts && a == addr,
        |a| eligible && a == addr,
        |a| (a == addr).then_some(at),
        || {
            |from, len| {
                assert!(len > 0);
                if from <= x && x < from + len {
                    assert!(!hit);
                    hit = true;
                }
                Some(())
            }
        },
    );
    let clear = eligible && (!shared || starts);
    let end = u128::from(at) + u128::from(slot);
    assert_eq!(result.is_err(), clear && end > u128::from(u64::MAX));
    let inside = at <= x && u128::from(x) < end;
    assert_eq!(hit, result.is_ok() && clear && inside && !(lo <= x && x < hi));
    kani::cover!(hit && shared && at < lo && lo < hi && hi == x, "shared slot reclaimed with a remaining tail");
    kani::cover!(inside && !hit && eligible && shared && !starts && x < lo, "retained shared atom");
}
