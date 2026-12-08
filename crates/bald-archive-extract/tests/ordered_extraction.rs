//! Compare the production event scheduler with a repeated left-to-right
//! archive scan. The three members have distinct strong definitions. Any
//! member can request any of the three, including itself.

use bald_archive_extract::member_order::ScheduledMembers;
use bald_archive_extract::{Frontier, IdState, SymbolIds};

struct Member {
    definition: [usize; 1],
    references: [usize; 3],
    count: usize,
}

impl SymbolIds for &Member {
    fn defined(&self) -> &[usize] {
        &self.definition
    }
    fn undefined(&self) -> &[usize] {
        &self.references[..self.count]
    }
}

fn check(demands: u8, eager: u8, edges: [u8; 3]) {
    let members: [Member; 3] = std::array::from_fn(|id| {
        let mut member = Member { definition: [id], references: [0; 3], count: 0 };
        for target in 0..3 {
            if edges[id] & (1 << target) != 0 {
                member.references[member.count] = target;
                member.count += 1;
            }
        }
        member
    });

    let mut wanted = demands & 7;
    let mut defined = eager & 7;
    let mut expected = [usize::MAX; 3];
    let mut count = 0;
    loop {
        let before = count;
        for (id, &outgoing) in edges.iter().enumerate() {
            let bit = 1 << id;
            if wanted & bit != 0 && defined & bit == 0 {
                expected[count] = id;
                count += 1;
                defined |= bit;
                wanted |= outgoing & 7;
            }
        }
        if before == count {
            break;
        }
    }

    let mut state = IdState::new(3).unwrap();
    state.add_definitions((0..3).filter(|id| eager & (1 << id) != 0)).unwrap();
    let mut scheduled = ScheduledMembers::default();
    let mut provider = |id| Some((0, id as u64));
    let mut order = |_, _| 0;
    let roots = (0..3).filter(|id| demands & (1 << id) != 0).map(|id| (id, false));
    scheduled.add_roots(&mut state, roots, &mut provider, &mut order).unwrap();
    let mut actual = [usize::MAX; 3];
    let mut loaded = 0;
    let mut load = |(_, offset): (usize, u64), _: &usize, _: &Frontier<'_>| {
        let id = offset as usize;
        actual[loaded] = id;
        loaded += 1;
        Ok(&members[id])
    };
    while scheduled.step(&mut state, &mut provider, &mut load, &mut order).unwrap() {}
    assert_eq!(actual, expected);
    assert_eq!(loaded, count);
    for id in 0..3 {
        assert_eq!(state.is_defined(id), defined & (1 << id) != 0);
    }
}

#[test]
fn archive_scan_matches_scheduled_loads() {
    for demands in 0..8 {
        for eager in 0..8 {
            for graph in 0..512 {
                let edges = std::array::from_fn(|id| ((graph >> (id * 3)) & 7) as u8);
                check(demands, eager, edges);
            }
        }
    }
}
