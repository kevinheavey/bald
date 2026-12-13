mod fixture;
use bald_macho_incr_slots_state::selector_refs::SelectorRefs;
use bald_macho_incr_state::StateView;

#[test]
fn adjacent_objects_slice_only_their_own_runs() {
    let mut state = fixture::state([0; 16]);
    for values in [vec![1, 3, 5, 100], vec![7, 9], vec![], vec![u64::MAX]] {
        let mut object = fixture::object(format!("{}.o", state.objects.len()));
        object.selector_refs = SelectorRefs::from_values(values.into_iter());
        state.objects.push(object);
    }
    let bytes = bald_test_support_par::par(|par| state.encode(par));
    let view = bald_test_support_par::par(|par| StateView::parse(par, &bytes)).unwrap();
    for (index, object) in state.objects.iter().enumerate() {
        let runs = view.encoded_selector_refs(index);
        assert_eq!(runs.encoded(), object.selector_refs.encoded());
        assert!(view.selector_refs(index).eq(object.selector_refs.values()));
    }
    assert!(view.encoded_selector_refs(usize::MAX).is_empty());
}
