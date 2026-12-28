use bald_resolve_demand_state::catalog::Names;

#[test]
fn an_inactive_slot_never_acquires_a_name() {
    let mut names = Names::new(1, 0, false);
    let first = names.insert(0, 3);
    let inactive = names.inactive_slot();
    let other = names.insert(64, 3);
    assert_eq!((first, inactive, other), (0, 1, 2));
    names.resize_for(1024, 1024);
    assert_eq!(names.find(0, 3).unwrap().0, first);
    assert_eq!(names.find(64, 3).unwrap().0, other);
    assert!(names.find(0, 4).is_none());
    assert_eq!(names.insert(0, 4), 3);
}
