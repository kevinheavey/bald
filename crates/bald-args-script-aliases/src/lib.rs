use bald_script_expr::{Assign, AssignId, Expr};
use bald_script_sections::Sections;

/// SEGMENT_START consumes the matching -Ttext/-Tdata/-Tbss override.
pub fn section_overrides(script: &Sections, starts: &[(String, u64)]) -> rustc_hash::FxHashMap<Vec<u8>, u64> {
    starts
        .iter()
        .filter(|(name, _)| {
            script.lld
                || !matches!(name.as_str(), ".text" | ".data" | ".bss")
                || script
                    .refs(|expr, found| {
                        if expr.any(&|e| matches!(e, Expr::SegmentStart(segment, _) if segment == &name[1..])) {
                            found.push(b"".as_slice());
                        }
                    })
                    .is_empty()
        })
        .map(|(name, address)| (name.as_bytes().to_vec(), *address))
        .collect()
}

/// Take the aliases whose targets are assigned, directly or by an alias taken
/// before: always the first one there is, as each assignment can enable others.
pub fn take_assigned_aliases(aliases: &mut Vec<(String, String)>, assigned: Vec<Vec<u8>>) -> Vec<(String, String)> {
    let mut assigned: rustc_hash::FxHashSet<_> = assigned.into_iter().collect();
    let mut waiting: rustc_hash::FxHashMap<Vec<u8>, Vec<usize>> = Default::default();
    let mut ready = std::collections::BinaryHeap::new();
    for (index, (_, target)) in aliases.iter().enumerate() {
        if assigned.contains(target.as_bytes()) {
            ready.push(std::cmp::Reverse(index));
        } else {
            waiting.entry(target.as_bytes().to_vec()).or_default().push(index);
        }
    }
    let mut taken = Vec::new();
    let mut left: Vec<_> = std::mem::take(aliases).into_iter().map(Some).collect();
    while let Some(std::cmp::Reverse(index)) = ready.pop() {
        let alias = left[index].take().unwrap();
        if assigned.insert(alias.0.as_bytes().to_vec()) {
            ready.extend(waiting.remove(alias.0.as_bytes()).into_iter().flatten().map(std::cmp::Reverse));
        }
        taken.push(alias);
    }
    aliases.extend(left.into_iter().flatten());
    taken
}

#[test]
fn assigned_aliases_are_taken_first_ready_first() {
    // Every target of five aliases, one of which repeats a name.
    let names = ["a", "b", "c", "d", "a", "x", "y"];
    for case in 0..7usize.pow(5) {
        let all: Vec<(String, String)> =
            (0..5).map(|i| (names[i].into(), names[case / 7usize.pow(i as u32) % 7].into())).collect();
        let (mut left, mut taken, mut assigned) = (all.clone(), Vec::new(), vec![String::from("x")]);
        while let Some(at) = left.iter().position(|(_, target)| assigned.contains(target)) {
            let alias = left.remove(at);
            assigned.push(alias.0.clone());
            taken.push(alias);
        }
        let mut aliases = all;
        assert_eq!(take_assigned_aliases(&mut aliases, vec![b"x".to_vec()]), taken);
        assert_eq!(aliases, left);
    }
    // Dependents before their targets.
    let mut aliases: Vec<_> = (0..100_000).rev().map(|i| (format!("s{}", i + 1), format!("s{i}"))).collect();
    assert_eq!(take_assigned_aliases(&mut aliases, vec![b"s0".to_vec()]).len(), 100_000);
}

/// Promote aliases read by an implicit script, discovered after CLI parsing.
pub fn implicit_assignments(script: Option<&Sections>, aliases: &mut Vec<(String, String)>) -> Vec<Assign> {
    if aliases.is_empty() {
        return Vec::new();
    }
    let Some(script) = script else {
        return Vec::new();
    };
    let reads = script.symbol_refs();
    if reads.is_empty() {
        return Vec::new();
    }
    let assigned: rustc_hash::FxHashSet<_> = script.symbols().into_iter().map(|(name, ..)| name).collect();
    // One alias cannot have an intermediate dependency. Move its strings into
    // the assignment instead of building traversal tables and cloning them.
    if let [(name, target)] = aliases.as_slice() {
        if !assigned.contains(name.as_bytes())
            && assigned.contains(target.as_bytes())
            && reads.contains(&name.as_bytes())
        {
            let (name, target) = aliases.pop().unwrap();
            return vec![Assign {
                wrapped_name: None,
                id: AssignId::from_u32(0),
                name: name.into(),
                expr: Expr::Sym(target.into()),
                overlay_boundary: false,
                provide: false,
                hidden: false,
            }];
        }
        return Vec::new();
    }
    let by_name: rustc_hash::FxHashMap<_, _> =
        aliases.iter().enumerate().map(|(i, (name, _))| (name.as_bytes(), i)).collect();
    let mut roots =
        reads.into_iter().filter(|name| !assigned.contains(*name)).filter_map(|name| by_name.get(name).copied());
    let Some(first) = roots.next() else {
        return Vec::new();
    };
    // Each alias is visited at most once across all script reads. Visiting
    // marks detect cycles; completed paths cache both successful promotion
    // and unresolved/cyclic tails. Reuse the path allocation between roots.
    #[repr(u8)]
    #[derive(Clone, Copy, PartialEq, Eq, bytemuck::Zeroable)]
    enum AliasState {
        Unseen = 0,
        Promoted,
        Visiting,
        Unresolved,
    }
    let mut states = bytemuck::allocation::zeroed_vec::<AliasState>(aliases.len());
    let mut path = Vec::new();
    let mut assigns = Vec::new();
    for mut index in std::iter::once(first).chain(roots) {
        if states[index] != AliasState::Unseen {
            continue;
        }
        let promote = loop {
            states[index] = AliasState::Visiting;
            path.push(index);
            let target = aliases[index].1.as_bytes();
            if assigned.contains(target) {
                break true;
            }
            let Some(&next) = by_name.get(target) else {
                break false;
            };
            match states[next] {
                AliasState::Unseen => index = next,
                AliasState::Promoted => break true,
                AliasState::Visiting | AliasState::Unresolved => break false,
            }
        };
        if promote {
            for index in path.drain(..).rev() {
                states[index] = AliasState::Promoted;
                let (name, target) = &aliases[index];
                assigns.push(Assign {
                    wrapped_name: None,
                    id: AssignId::from_u32(0),
                    name: name.clone().into(),
                    expr: Expr::Sym(target.clone().into()),
                    overlay_boundary: false,
                    provide: false,
                    hidden: false,
                });
            }
        } else {
            for index in path.drain(..) {
                states[index] = AliasState::Unresolved;
            }
        }
    }
    let mut index = 0;
    aliases.retain(|_| {
        let promote = states[index] == AliasState::Promoted;
        index += 1;
        !promote
    });
    assigns
}
