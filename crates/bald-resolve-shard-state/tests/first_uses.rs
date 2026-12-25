use bald_resolve_shard_state::first_uses::FirstUses;
use bald_resolve_shard_state::{ShardGlobalId, numbers_fit};
use std::mem::MaybeUninit;

#[test]
fn each_value_is_made_once_and_kept() {
    let mut cells: Vec<MaybeUninit<String>> = (0..130).map(|_| MaybeUninit::uninit()).collect();
    let mut values = FirstUses::new(&mut cells);
    for round in 0..3 {
        for index in (0..130u32).rev() {
            let value = values.get(ShardGlobalId::from_u32(index), || format!("{index} "));
            assert_eq!(value.len(), format!("{index} ").len() + round);
            value.push('+');
        }
    }
    let values = values.finish();
    assert_eq!(values.len(), 130);
    for (index, value) in values.iter_mut().enumerate() {
        assert_eq!(*value, format!("{index} +++"));
        // The cells do not drop their values.
        std::mem::take(value);
    }
}

#[test]
fn a_shard_has_numbers_for_exactly_its_mask() {
    let most = 1 << 28;
    assert!(numbers_fit(0, most) && numbers_fit(most, 0) && numbers_fit(most - 1, 1));
    assert!(!numbers_fit(1, most) && !numbers_fit(most, 1) && !numbers_fit(u32::MAX, u32::MAX));
}
