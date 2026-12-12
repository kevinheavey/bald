use super::FIRST;
#[kani::proof]
#[kani::unwind(4)]
fn scratch_is_reset_and_spaces_are_independent() {
    let [x, y, z] = kani::any::<[u32; 3]>();
    let table = [vec![x, y, z], vec![x]];
    let mut scratch = [vec![kani::any(), kani::any()], vec![kani::any(), kani::any()]];
    let in_range = |v| (FIRST..FIRST + 34).contains(&v);
    let valid = in_range(x) && in_range(y) && in_range(z) && x != y && x != z && y != z;
    assert_eq!(super::check_indices(&table, [34; 2], &mut scratch).is_ok(), valid);
    kani::cover!(valid && x == FIRST + 31 && y == FIRST + 32, "adjacent bitmap words");
}
#[kani::proof]
#[kani::unwind(5)]
fn inverse_preserves_holes() {
    let [x, y] = kani::any::<[u32; 2]>();
    let inverse = super::inverse(&[vec![x, y], vec![y]], [4, 4]);
    let valid = (FIRST..FIRST + 4).contains(&x) && (FIRST..FIRST + 4).contains(&y) && x != y;
    assert_eq!(inverse.is_ok(), valid);
    if let Ok([types, ids]) = inverse {
        let slot: usize = kani::any();
        kani::assume(slot < 4);
        let value = FIRST + slot as u32;
        assert_eq!(
            types[slot],
            if value == x {
                FIRST
            } else if value == y {
                FIRST + 1
            } else {
                0
            }
        );
        assert_eq!(ids[slot], if value == y { FIRST } else { 0 });
        kani::cover!(types[slot] == 0 && x > y, "hole in reversed order");
    }
}
#[kani::proof]
#[kani::unwind(4)]
fn function_id_uses_both_spaces() {
    let from = |x: u8| FIRST - 1 + u32::from(x % 4);
    let (id, ty) = (from(kani::any()), from(kani::any()));
    let mut record = [0; 16];
    record[..4].copy_from_slice(&[14, 0, 1, 0x16]);
    record[4..8].copy_from_slice(&id.to_le_bytes());
    record[8..12].copy_from_slice(&ty.to_le_bytes());
    let names: [u8; 4] = kani::any();
    record[12..].copy_from_slice(&names);
    let types = [FIRST + 7, 0];
    let ids = [FIRST + 8, FIRST + 9];
    let mut out = Vec::with_capacity(16);
    let refs =
        [super::Reference { at: 4, space: super::Space::Id }, super::Reference { at: 8, space: super::Space::Type }];
    let ok = super::rewrite_references(&record, &[types.to_vec(), ids.to_vec()], &mut out, &refs).is_ok();
    assert_eq!(ok, id <= FIRST + 1 && ty <= FIRST);
    if ok {
        if id >= FIRST {
            record[4..8].copy_from_slice(&(id + 8).to_le_bytes());
        }
        if ty == FIRST {
            record[8..12].copy_from_slice(&(FIRST + 7).to_le_bytes());
        }
        assert_eq!(out.len(), 16);
        let i: usize = kani::any();
        kani::assume(i < 16);
        assert_eq!(out[i], record[i]);
        kani::cover!(id == ty && id == FIRST, "same input index in distinct namespaces");
    }
}
