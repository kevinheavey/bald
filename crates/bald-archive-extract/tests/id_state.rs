use bald_archive_extract::IdState;
use bald_archive_providers::MemberOrder;

#[test]
fn dense_presence_can_restart_and_grow_without_stale_reference_bits() {
    let mut state = IdState::new(1).unwrap();
    state.add_definitions([3]).unwrap();
    assert!(state.reference(3).unwrap());
    assert!(!state.reference(3).unwrap());
    assert!(!state.referenced_undefined(3));
    assert!(state.reference(1000).unwrap());
    assert!(state.referenced_undefined(1000));
    state.clear();
    assert!(!state.is_defined(3));
    assert!(!state.referenced_undefined(1000));
    assert!(state.reference(3).unwrap());
    assert!(state.referenced_undefined(3));
    state.add_definitions([3]).unwrap();
    assert!(!state.referenced_undefined(3));
    assert!(state.reference(usize::MAX).is_err());
}

#[test]
fn inspecting_a_provider_does_not_select_or_skip_it() {
    let mut order = MemberOrder::<usize>::new([vec![1, 2], vec![1], vec![3]]);
    assert_eq!(order.first_unselected_provider(&1), Some(0));
    assert_eq!(order.first_unselected_provider(&2), Some(0));
    assert!(!order.is_selected(0));
    assert_eq!(order.first_unselected_provider(&9), None);
    assert_eq!(order.select([&2]), Some(0));
    assert_eq!(order.first_unselected_provider(&1), Some(1));
    assert_eq!(order.first_unselected_provider(&2), None);
    assert_eq!(order.select([&1, &3]), Some(1));
    assert_eq!(order.select([&3]), Some(2));
}
