//! GNU archive extraction and binding when several files can supply a name.
use rustc_hash::{FxHashMap, FxHashSet};
use std::hash::Hash;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Binding {
    Weak,
    Strong,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Definition {
    owner: usize,
    binding: Binding,
}

impl Definition {
    fn with(self, incoming: Self) -> Option<Self> {
        match (self.binding, incoming.binding) {
            (_, Binding::Weak) => Some(self),
            (Binding::Weak, Binding::Strong) => Some(incoming),
            (Binding::Strong, Binding::Strong) => None,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Search {
    Positional,
    Lazy,
}

pub struct Member<N> {
    pub definitions: Vec<(N, Binding)>,
    pub demands: Vec<N>,
}

/// Equal positions form one archive, with one indexed provider per name
/// within that archive. The first `direct` owners are direct inputs.
/// The caller supplies one position and one initially clear selection bit per owner.
/// None requests full resolution (including duplicate strong definitions).
pub fn scan<N: Copy + Hash + Eq>(
    members: &[Member<N>],
    direct: usize,
    positions: &[usize],
    search: Search,
    selected: &mut [bool],
) -> Option<FxHashMap<N, usize>> {
    let mut owners = FxHashMap::default();
    let mut pending = FxHashSet::default();
    let mut earlier: FxHashMap<N, usize> = FxHashMap::default();
    // Only a nested backward request needs to know whether the next name
    // is unique across past and future inputs.
    let contested = std::cell::OnceCell::new();
    let unique = |name: N| {
        let names = contested.get_or_init(|| {
            let mut seen = FxHashSet::default();
            members
                .iter()
                .flat_map(|m| &m.definitions)
                .filter_map(|&(name, _)| (!seen.insert(name)).then_some(name))
                .collect::<FxHashSet<_>>()
        });
        !names.contains(&name)
    };
    let mut order: Vec<_> = (0..members.len()).collect();
    order.sort_by_key(|&i| positions[i]);
    for group in order.chunk_by(|&a, &b| positions[a] == positions[b]) {
        let archive = group[0] >= direct;
        let mut local = FxHashMap::default();
        let mut queue = Vec::new();
        if archive {
            for &i in group {
                for &(name, _) in &members[i].definitions {
                    if local.insert(name, i).is_some() {
                        return None;
                    }
                    if pending.contains(&name) {
                        queue.push(i);
                    }
                }
            }
        } else {
            queue.push(group[0]);
        }
        while let Some(i) = queue.pop() {
            if std::mem::replace(&mut selected[i], true) {
                continue;
            }
            for &(name, binding) in &members[i].definitions {
                use std::collections::hash_map::Entry;
                let incoming = Definition { owner: i, binding };
                match owners.entry(name) {
                    Entry::Vacant(v) => {
                        v.insert(incoming);
                    }
                    Entry::Occupied(mut o) => {
                        o.insert(o.get().with(incoming)?);
                    }
                }
                pending.remove(&name);
            }
            for &name in &members[i].demands {
                if !owners.contains_key(&name) && pending.insert(name) {
                    if let Some(&provider) = earlier.get(&name) {
                        // With one outstanding extraction, a chain of unique
                        // previously seen providers has exactly one next member.
                        let serial = match members[provider].demands.as_slice() {
                            [] => true,
                            [next] => earlier.contains_key(next) && unique(*next),
                            _ => false,
                        };
                        if !queue.is_empty() || members[i].demands.len() != 1 || !serial {
                            return None;
                        }
                        queue.push(provider);
                    } else if let Some(&provider) = local.get(&name) {
                        queue.push(provider);
                    }
                }
            }
        }
        if search == Search::Lazy {
            for (name, owner) in local {
                earlier.entry(name).or_insert(owner);
            }
        }
    }
    pending.is_empty().then(|| owners.into_iter().map(|(name, d)| (name, d.owner)).collect())
}

#[cfg(kani)]
mod proofs {
    use super::{Binding, Definition};

    #[kani::proof]
    #[kani::unwind(5)]
    fn winning_definition_agrees_with_ranking_the_loaded_owners() {
        let loaded: [bool; 4] = kani::any();
        let strong: [bool; 4] = kani::any();
        let mut winner: Option<Definition> = None;
        let mut conflict = false;
        for owner in 0..4 {
            if loaded[owner] {
                let incoming =
                    Definition { owner, binding: if strong[owner] { Binding::Strong } else { Binding::Weak } };
                winner = match winner {
                    None => Some(incoming),
                    Some(previous) => previous.with(incoming),
                };
                if winner.is_none() {
                    conflict = true;
                    break;
                }
            }
        }
        let mut strong_owners = (0..4).filter(|&i| loaded[i] && strong[i]);
        let first_strong = strong_owners.next();
        assert!(conflict == strong_owners.next().is_some());
        if !conflict {
            assert!(winner.map(|d| d.owner) == first_strong.or_else(|| (0..4).find(|&i| loaded[i])));
            assert!(winner.is_some_and(|d| d.binding == Binding::Strong) == first_strong.is_some());
        }
        kani::cover!(
            winner.is_some_and(|d| d.owner == 3) && loaded[0] && !strong[0],
            "late strong definition replaces early weak"
        );
        kani::cover!(conflict, "two selected strong definitions conflict");
    }
}
