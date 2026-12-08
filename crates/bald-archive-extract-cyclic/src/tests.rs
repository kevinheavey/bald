use super::*;
use bald_archive_extract::IdState;

type Member = (usize, u64);

/// A member's (defined, undefined) names.
fn run(
    first: &[Option<Member>],
    later: &Later,
    period: u64,
    members: &FxHashMap<Member, (Vec<usize>, Vec<usize>)>,
    roots: &[usize],
) -> Vec<Member> {
    let libraries = Libraries { first, later, period };
    let mut order = Vec::new();
    let (pulled, _) = extend(
        IdState::new(first.len()).unwrap(),
        [],
        roots.iter().map(|&id| (id, false, 0)),
        |id, from| libraries.find(id, from).map(|(member, time, _)| (member, time)),
        |member: Member, _: &usize, _: &Frontier<'_>| {
            order.push(member);
            let (defined, undefined) = members[&member].clone();
            Ok(bald_archive_providers::Symbols { defined, undefined, ..Default::default() })
        },
    )
    .unwrap();
    assert_eq!(pulled.len(), order.len());
    order
}

#[test]
fn a_member_s_references_search_its_own_library_first() {
    // Slot 0 is main.obj, 1 a.lib, 2 b.lib. Names: call_b, call_a, print,
    // __imp_print. Each library holds an import member for print (offset
    // 10) and an object (offset 20).
    let (call_b, call_a, print, imp) = (0, 1, 2, 3);
    let first = [Some((2, 20)), Some((1, 20)), Some((1, 10)), Some((1, 10))];
    let mut later = Later::default();
    later.add(print, (1, 10), (2, 10));
    later.add(imp, (1, 10), (2, 10));
    later.add(imp, (1, 10), (2, 10));
    let members: FxHashMap<Member, _> = [
        ((1, 10), (vec![print, imp], vec![])),
        ((1, 20), (vec![call_a], vec![imp])),
        ((2, 10), (vec![print, imp], vec![])),
        ((2, 20), (vec![call_b], vec![call_a, print])),
    ]
    .into_iter()
    .collect();
    // b.obj's print binds to b.lib's import; a.obj, found by wrapping round,
    // then finds __imp_print defined.
    assert_eq!(run(&first, &later, 3, &members, &[call_b]), [(2, 20), (2, 10), (1, 20)]);
    // A command-line reference searches from the first library.
    assert_eq!(run(&first, &later, 3, &members, &[print]), [(1, 10)]);
}

#[test]
fn a_search_wraps_round_once_past_the_last_library() {
    let later = Later::default();
    let first = [Some((1, 0))];
    let libraries = Libraries { first: &first, later: &later, period: 4 };
    assert_eq!(libraries.find(0, 0), Some(((1, 0), 1, false)));
    assert_eq!(libraries.find(0, 1), Some(((1, 0), 1, false)));
    assert_eq!(libraries.find(0, 3), Some(((1, 0), 5, true)));
    assert_eq!(libraries.find(0, 6), Some(((1, 0), 9, true)));
    assert_eq!(libraries.find(1, 0), None);
}

#[test]
fn the_walk_reaches_libraries_in_order_whatever_the_reference_order() {
    // Slots 1..=3 are libraries. A member of library 3 references x and
    // y: x is in library 1 only, y in library 2 and 3. The member for x
    // defines y too, but library 3's y is searched first.
    let (root, x, y) = (0, 1, 2);
    let first = [Some((3, 0)), Some((1, 0)), Some((2, 0))];
    let mut later = Later::default();
    later.add(y, (2, 0), (3, 5));
    let members: FxHashMap<Member, _> = [
        ((3, 0), (vec![root], vec![x, y])),
        ((1, 0), (vec![x, y], vec![])),
        ((2, 0), (vec![y], vec![])),
        ((3, 5), (vec![y], vec![])),
    ]
    .into_iter()
    .collect();
    assert_eq!(run(&first, &later, 4, &members, &[root]), [(3, 0), (3, 5), (1, 0)]);
}
