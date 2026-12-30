use bald_archive_extract::{
    IdState,
    member_order::{ScheduledMembers, extend},
};
use bald_archive_providers::Symbols;
#[test]
fn forward_references_join_the_walk_and_backward_references_wait() {
    let mut order = Vec::new();
    extend(
        IdState::new(5).unwrap(),
        [],
        [1, 4],
        |id| Some((0, id as u64)),
        |(_, offset), _, _| {
            order.push(offset);
            Ok(Symbols {
                defined: vec![offset as usize],
                undefined: match offset {
                    1 => vec![3],
                    3 => vec![2],
                    _ => vec![],
                },
            })
        },
    )
    .unwrap();
    assert_eq!(order, [1, 3, 4, 2]);
}
#[test]
fn a_definition_from_an_earlier_member_cancels_a_pending_map_claim() {
    let mut order = Vec::new();
    extend(
        IdState::new(3).unwrap(),
        [],
        [1, 2],
        |id| Some((0, id as u64)),
        |(_, offset), _, _| {
            order.push(offset);
            Ok(Symbols { defined: vec![1, 2], undefined: vec![] })
        },
    )
    .unwrap();
    assert_eq!(order, [1]);
}
/// Member 1 asks for 3, which members 0 and 2 both have. GNU ld goes on to 2, and never sees 0.
#[test]
fn a_member_asks_the_rest_of_its_archive_first() {
    let mut order = Vec::new();
    let mut state = IdState::new(4).unwrap();
    let mut members = ScheduledMembers::default();
    let mut definer = |id| Some((0, if id == 3 { 0 } else { id as u64 }));
    let mut schedule = |_, _| 0;
    members.add_roots(&mut state, [1], &mut definer, &mut schedule).unwrap();
    let mut load = |(_, offset), _: &usize, _: &bald_archive_extract::Frontier<'_>| {
        order.push(offset);
        Ok(if offset == 1 {
            Symbols { defined: vec![1], undefined: vec![3] }
        } else {
            Symbols { defined: vec![3], undefined: vec![] }
        })
    };
    let after = |id, reader: (usize, u64)| (id == 3 && reader.1 < 2).then_some((0, 2));
    while members.step_with_retry(&mut state, &mut definer, &mut load, &mut schedule, |_, _, _| None, after).unwrap() {}
    assert_eq!(order, [1, 2]);
}
