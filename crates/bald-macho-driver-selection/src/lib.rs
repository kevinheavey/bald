//! Register lazy names in input order and resolve loaded members immediately.
use anyhow::Result;
use bald_archive_extract::IdState;
use bald_archive_providers::Symbols;
use rustc_hash::FxHashSet;

/// Issued once per member by the first successful insertion into `pulled`.
/// The handle travels down the reference stack until all dependencies finish.
pub struct Selected {
    member: usize,
    read: usize,
}

impl Selected {
    pub fn take<T>(self, members: &mut [Option<T>]) -> T {
        members[self.member].take().expect("first load owns the member")
    }

    /// How many members were loaded before this one. The first weak copy of a
    /// name in this order is the one that ld64 and ld64.lld keep.
    pub fn read(&self) -> usize {
        self.read
    }
}

/// The members to load, in the order in which ld64.lld places them: each after
/// those that its references load.
pub fn extract(
    symbol_count: usize,
    defined: impl IntoIterator<Item = usize>,
    roots: impl IntoIterator<Item = usize>,
    definers: &[usize],
    mut load: impl FnMut(usize, usize) -> Result<Symbols<usize>>,
) -> Result<Vec<Selected>> {
    let mut state = IdState::new(symbol_count)?;
    state.add_definitions(defined)?;
    // IDs were interned in first-definition order. A pending bit therefore
    // names the next archive-index entry that loads a member. Skip entire
    // unused words, including large archives with only a few needed members.
    let mut pending = vec![0u64; symbol_count.div_ceil(64)];
    for id in roots {
        if state.reference(id)? && !state.is_defined(id) && definers[id] != usize::MAX {
            pending[id / 64] |= 1 << (id % 64);
        }
    }
    let mut pulled = FxHashSet::default();
    let mut stack = Vec::new();
    let mut ordered = Vec::new();
    let mut pull = |name, state: &mut IdState, pulled: &mut FxHashSet<_>, stack: &mut Vec<_>| {
        let member = definers[name];
        let read = pulled.len();
        if member != usize::MAX && pulled.insert(member) {
            let Symbols { defined, undefined } = load(member, name)?;
            state.add_definitions(defined)?;
            stack.push((Selected { member, read }, undefined.into_iter()));
        }
        Ok::<_, anyhow::Error>(())
    };
    let mut word = 0;
    while word < pending.len() {
        if pending[word] == 0 {
            word += 1;
            continue;
        }
        let bit = pending[word].trailing_zeros() as usize;
        pending[word] &= !(1 << bit);
        let registered = word * 64 + bit;
        if state.is_defined(registered) {
            continue;
        }
        pull(registered, &mut state, &mut pulled, &mut stack)?;
        while let Some((_, references)) = stack.last_mut() {
            let Some(id) = references.next() else {
                ordered.push(stack.pop().unwrap().0);
                continue;
            };
            let first = state.reference(id)?;
            if state.is_defined(id) || definers[id] == usize::MAX {
                continue;
            }
            if id <= registered {
                // This provider's lazy name was already registered. Fetch it
                // before looking at the loaded object's next undefined name.
                pull(id, &mut state, &mut pulled, &mut stack)?;
            } else if first {
                pending[id / 64] |= 1 << (id % 64);
            }
        }
    }
    Ok(ordered)
}

#[cfg(test)]
mod tests {
    use super::extract;
    use bald_archive_providers::Symbols;

    fn selected(definers: &[usize], roots: &[usize], members: &[(Vec<usize>, Vec<usize>)]) -> Vec<usize> {
        let mut selected = Vec::new();
        extract(definers.len(), [], roots.iter().copied(), definers, |member, _| {
            selected.push(member);
            Ok(Symbols { defined: members[member].0.clone(), undefined: members[member].1.clone() })
        })
        .unwrap();
        selected
    }

    #[test]
    fn immediate_recursive_loads_finish_before_the_requesting_member() {
        let members = [(vec![0], vec![]), (vec![1], vec![2]), (vec![2], vec![0])];
        let order = extract(3, [], [1], &[0, 1, 2], |member, _| {
            Ok(Symbols { defined: members[member].0.clone(), undefined: members[member].1.clone() })
        })
        .unwrap();
        // Read as 1, 2, 0, and placed as 1, 0, 2.
        assert_eq!(order.iter().map(super::Selected::read).collect::<Vec<_>>(), [0, 2, 1]);
        let mut storage = [Some(0), Some(1), Some(2)];
        assert_eq!(order.into_iter().map(|member| member.take(&mut storage)).collect::<Vec<_>>(), [1, 0, 2]);
    }

    #[test]
    fn overlapping_roots_issue_one_handle() {
        let order =
            extract(2, [], [1, 0, 1], &[0, 0], |_, _| Ok(Symbols { defined: vec![0, 1], undefined: vec![] })).unwrap();
        let mut storage = [Some(1), Some(2)];
        let selected: Vec<_> = order.into_iter().map(|member| member.take(&mut storage)).collect();
        assert_eq!(selected, [1]);
        assert_eq!(storage, [None, Some(2)]);
    }

    #[test]
    fn initial_demands_use_archive_order_even_when_names_are_reversed() {
        let members = [(vec![0], vec![]), (vec![0, 1], vec![])];
        assert_eq!(selected(&[0, 1], &[1, 0], &members), [0, 1]);
    }

    #[test]
    fn newly_loaded_references_see_only_previously_registered_lazy_names() {
        // hook, weak filler+hook, requester: fetching filler defines hook
        // before the requester's next reference, so the hook archive stays lazy.
        let before = [(vec![0], vec![]), (vec![0, 1], vec![]), (vec![2], vec![1, 0])];
        assert_eq!(selected(&[0, 1, 2], &[2], &before), [2, 1]);
        // hook, requester, weak filler+hook: filler is not registered yet, so
        // hook is fetched before the later filler archive is encountered.
        let after = [(vec![0], vec![]), (vec![1], vec![2, 0]), (vec![0, 2], vec![])];
        assert_eq!(selected(&[0, 1, 2], &[1], &after), [1, 0, 2]);
    }
}
