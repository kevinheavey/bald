use bald_input_types::GlobalId;
use bald_layout_dyn_select::{ImportFlags, RefFlags};

#[test]
fn forced_roots_have_presence_even_without_reference_bits() {
    let [root, input, absent] = [0, 1, 2].map(GlobalId::from_u32);
    let direct = RefFlags(RefFlags::DIRECT);
    let sparse = ImportFlags::Sparse([(root, RefFlags(0)), (input, direct)].into_iter().collect());
    let dense = ImportFlags::Dense(vec![RefFlags(0), direct, RefFlags(0)]);
    assert_eq!(sparse[&root].0, 0);
    assert!(sparse.contains_key(&root));
    assert!(dense.get(&root).is_none());
    for flags in [&sparse, &dense] {
        assert!(flags[&input].direct());
        assert!(flags.get(&absent).is_none());
        assert!(!flags.contains_key(&GlobalId::from_u32(3)));
    }
}
