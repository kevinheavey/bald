{
    // The real cache starts with exactly these three empty cells in
    // materialized_members_only_pass_strong_references as well.
    assert!(member_refs.len() == 3);
    assert!(member_refs[0].get().is_none());
    assert!(member_refs[1].get().is_none());
    assert!(member_refs[2].get().is_none());
    |index| prepared_refs(index, dependency)
}
