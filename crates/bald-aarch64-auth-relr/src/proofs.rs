#[kani::proof]
fn partition_and_reservation_converge_or_fall_back() {
    let mut state = super::State { packed: kani::any(), ..Default::default() };
    let initial = state.packed;
    let (available, required, packed): (u64, u64, u64) = kani::any();
    let (next, settled) = state.next_hints(available, required, packed);
    assert_eq!(settled, initial == packed && available >= required);
    assert_eq!(next.fallback, packed < initial);
    if next.fallback {
        assert_eq!((next.bytes, next.packed), (0, 0));
    } else {
        assert_eq!((next.bytes, next.packed), (available.max(required), packed));
    }
    state.packed = next.packed;
    state.fallback = next.fallback;
    let later: u64 = kani::any();
    let (last, fits) = state.next_hints(next.bytes, required, later);
    if next.fallback || later < packed {
        assert!(last.fallback && last.bytes == 0 && last.packed == 0);
        assert_eq!(fits, next.fallback && required == 0);
    } else {
        assert_eq!(fits, later == packed);
        assert_eq!(last.bytes, next.bytes);
    }
    kani::cover!(next.fallback && later > initial, "rebound after shrink");
}
