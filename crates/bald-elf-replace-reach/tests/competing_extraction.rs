use bald_elf_replace_reach::archive::ordered::{Binding, Member, Search, scan};

/// Repeatedly read each archive until a complete pass adds nothing. Determine
/// its final winners separately by ranking the definitions in load order.
fn fresh(rows: &[Member<u8>], positions: &[usize; 4], search: Search) -> Option<(Vec<bool>, [Option<usize>; 2])> {
    let mut loaded: Vec<usize> = Vec::new();
    let requested = |loaded: &[usize], name| {
        loaded.iter().any(|&i| rows[i].demands.contains(&name))
            && !loaded.iter().any(|&i| rows[i].definitions.iter().any(|&(s, _)| s == name))
    };
    for at in 0..4 {
        if let Some(direct) = positions[..2].iter().position(|&pos| pos == at) {
            loaded.push(direct);
            if search == Search::Positional {
                continue;
            }
        }
        loop {
            let before = loaded.len();
            let mut eligible = [2, 3];
            eligible.sort_by_key(|&i| positions[i]);
            for i in eligible {
                if (positions[i] == at || search == Search::Lazy && positions[i] < at)
                    && !loaded.contains(&i)
                    && rows[i].definitions.iter().any(|&(s, _)| requested(&loaded, s))
                {
                    loaded.push(i);
                }
            }
            if loaded.len() == before {
                break;
            }
        }
    }
    let mut winners = [None; 2];
    for name in 0..2 {
        if requested(&loaded, name) {
            return None;
        }
        let definitions: Vec<_> = loaded
            .iter()
            .flat_map(|&i| {
                rows[i].definitions.iter().filter(move |&&(s, _)| s == name).map(move |&(_, binding)| (i, binding))
            })
            .collect();
        let mut strong = definitions.iter().filter(|(_, binding)| *binding == Binding::Strong);
        winners[name as usize] = strong.next().or_else(|| definitions.first()).map(|&(i, _)| i);
        if strong.next().is_some() {
            return None;
        }
    }
    Some(((0..4).map(|i| loaded.contains(&i)).collect(), winners))
}

#[test]
fn selected_members_and_winners_match_fresh_extraction() {
    let shapes: Vec<_> = (0..5)
        .flat_map(|defined| {
            (0..4).map(move |requests| Member {
                definitions: match defined {
                    0 => vec![],
                    d => vec![((d - 1) / 2, if d % 2 == 0 { Binding::Strong } else { Binding::Weak })],
                },
                demands: (0..2).filter(|n| requests & (1 << n) != 0).collect(),
            })
        })
        .collect();
    for mut shape in 0..shapes.len().pow(4) {
        let rows: [_; 4] = std::array::from_fn(|_| {
            let row = &shapes[shape % shapes.len()];
            shape /= shapes.len();
            Member { definitions: row.definitions.clone(), demands: row.demands.clone() }
        });
        for positions in [[0, 1, 2, 3], [0, 2, 1, 3], [1, 3, 0, 2], [0, 2, 1, 1]] {
            if positions[2] == positions[3]
                && rows[2].definitions.iter().any(|(a, _)| rows[3].definitions.iter().any(|(b, _)| a == b))
            {
                continue; // This archive would have a repeated index entry.
            }
            for search in [Search::Positional, Search::Lazy] {
                let mut selected = [false; 4];
                let observed = scan(&rows, 2, &positions, search, &mut selected)
                    .map(|owners| (selected.to_vec(), [owners.get(&0).copied(), owners.get(&1).copied()]));
                if search == Search::Positional || observed.is_some() {
                    assert_eq!(observed, fresh(&rows, &positions, search));
                }
            }
        }
    }
}

#[test]
fn an_earlier_lazy_provider_is_eligible_until_a_definition_satisfies_the_name() {
    use Binding::{Strong, Weak};
    let rows = [
        Member { definitions: vec![], demands: vec![0] },
        Member { definitions: vec![(0, Weak)], demands: vec![] },
        Member { definitions: vec![(0, Strong)], demands: vec![] },
    ];
    let mut members = [false; 3];
    // A positional link visits the weak archive too early. The lazy linker
    // can still use it, including when both libraries precede the caller.
    let positional = scan(&rows, 1, &[1, 0, 2], Search::Positional, &mut members).unwrap();
    assert_eq!((members, positional.get(&0)), ([true, false, true], Some(&2)));
    for order in [[1, 0, 2], [2, 0, 1], [2, 1, 0]] {
        members.fill(false);
        let expected = if order[1] < order[2] { 1 } else { 2 };
        let lazy = scan(&rows, 1, &order, Search::Lazy, &mut members).unwrap();
        assert_eq!(lazy.get(&0), Some(&expected));
        assert_eq!(members, [true, expected == 1, expected == 2]);
    }
    members.fill(false);
    let lazy = scan(&rows, 1, &[0, 1, 2], Search::Lazy, &mut members).unwrap();
    assert_eq!((members, lazy.get(&0)), ([true, true, false], Some(&1)));
}
