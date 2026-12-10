use bald_archive_providers::IdMemberOrder;

#[test]
fn unique_index_matches_general_index_for_every_needed_subset() {
    let members = [vec![4, 0], vec![], vec![2], vec![1, 3]];
    for mask in 0..128 {
        let needed: Vec<_> = (0..7).filter(|id| mask & (1 << id) != 0).collect();
        let mut unique = IdMemberOrder::new_unique(7, &members).unwrap();
        let mut general = IdMemberOrder::new(7, &members).unwrap();
        loop {
            for id in 0..9 {
                assert_eq!(unique.first_unselected_provider(&id), general.first_unselected_provider(&id));
            }
            let selected = unique.select(needed.iter().rev());
            assert_eq!(selected, general.select(&needed));
            for member in 0..members.len() {
                assert_eq!(unique.is_selected(member), general.is_selected(member));
            }
            if selected.is_none() {
                break;
            }
        }
    }
}

#[test]
fn unique_index_checks_repeated_ids_and_domain() {
    assert!(IdMemberOrder::new_unique(2, [vec![0], vec![0]]).is_err());
    assert!(IdMemberOrder::new_unique(2, [vec![0, 0]]).is_err());
    assert!(IdMemberOrder::new_unique(2, [vec![2]]).is_err());
    let mut empty = IdMemberOrder::new_unique(0, [Vec::<usize>::new()]).unwrap();
    assert_eq!(empty.select([&0]), None);
}
