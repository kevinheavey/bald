use super::{FunctionIndex as F, TableSlot as T, select_slot};
#[kani::proof]
#[kani::unwind(4)]
fn slots_are_stable_and_dense() {
    let elements: Option<(u32, u32)> = kani::any();
    let min: Option<u32> = kani::any();
    let (base, n) = elements.unwrap_or((1, 0));
    kani::assume(u64::from(base) + u64::from(n) < u64::from(u32::MAX));
    let start = base + n;
    let mut added = Vec::with_capacity(2);
    let old = T(kani::any());
    assert_eq!(select_slot(Some(old), elements, min, &mut added, F(0)).map(|s| s.0), Some(old.0));
    assert!(added.is_empty());
    let first = select_slot(None, elements, min, &mut added, F(1)).map(|s| s.0);
    if elements.is_none() && min.is_some_and(|m| m > 1) {
        assert!(first.is_none() && added.is_empty());
        kani::cover!(true, "unsupported growth");
        return;
    }
    assert_eq!(first, Some(start));
    assert_eq!(select_slot(None, elements, min, &mut added, F(2)).map(|s| s.0), Some(start + 1));
    assert_eq!(select_slot(None, elements, min, &mut added, F(1)).map(|s| s.0), first);
    assert_eq!(added.len(), 2);
    assert_eq!((added[0], added[1]), (F(1), F(2)));
    kani::cover!(elements.is_none() && min.is_none(), "null slot reserved");
}
