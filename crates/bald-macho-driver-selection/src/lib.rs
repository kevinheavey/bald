//! Register lazy names in input order and resolve loaded members immediately.
use anyhow::Result;
use bald_archive_extract::IdState;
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

    /// The member's place among those given to select from.
    pub fn member(&self) -> usize {
        self.member
    }

    /// How many members were loaded before this one. The first weak copy of a
    /// name in this order is the one that ld64 and ld64.lld keep.
    pub fn read(&self) -> usize {
        self.read
    }
}

/// The members to load, in the order in which ld64.lld places them: each after
/// those that its references load. `load` gives what a member defines and what
/// it refers to, and the name that it is loaded for.
///
/// `forced` are members to load first, whatever refers to them. They come after
/// the whole command line, so all their references load members at once.
pub fn extract<D: IntoIterator<Item = usize>, U: IntoIterator<Item = usize>>(
    symbol_count: usize,
    defined: impl IntoIterator<Item = usize>,
    roots: impl IntoIterator<Item = usize>,
    definers: &[usize],
    forced: &[usize],
    mut load: impl FnMut(usize, Option<usize>) -> Result<(D, U)>,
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
    // None of them is loaded for a reference of another.
    let mut pulled: FxHashSet<usize> = forced.iter().copied().collect();
    let mut stack = Vec::new();
    let mut ordered = Vec::new();
    let mut reads = 0..;
    let mut pull = |member: usize, name, state: &mut IdState, stack: &mut Vec<_>| {
        let (defined, undefined) = load(member, name)?;
        state.add_definitions(defined)?;
        let read = reads.next().expect("fewer members than numbers");
        stack.push((Selected { member, read }, undefined.into_iter()));
        Ok::<_, anyhow::Error>(())
    };
    let mut forced = forced.iter();
    let mut word = 0;
    loop {
        // The names registered so far are those up to this one.
        let registered = if let Some(&member) = forced.next() {
            pull(member, None, &mut state, &mut stack)?;
            usize::MAX
        } else if word == pending.len() {
            break;
        } else if pending[word] == 0 {
            word += 1;
            continue;
        } else {
            let bit = pending[word].trailing_zeros() as usize;
            pending[word] &= !(1 << bit);
            let id = word * 64 + bit;
            if state.is_defined(id) {
                continue;
            }
            if definers[id] != usize::MAX && pulled.insert(definers[id]) {
                pull(definers[id], Some(id), &mut state, &mut stack)?;
            }
            id
        };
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
                if pulled.insert(definers[id]) {
                    pull(definers[id], Some(id), &mut state, &mut stack)?;
                }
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

    fn selected(definers: &[usize], roots: &[usize], members: &[(Vec<usize>, Vec<usize>)]) -> Vec<usize> {
        let mut selected = Vec::new();
        extract(definers.len(), [], roots.iter().copied(), definers, &[], |member, _| {
            selected.push(member);
            Ok(members[member].clone())
        })
        .unwrap();
        selected
    }

    #[test]
    fn immediate_recursive_loads_finish_before_the_requesting_member() {
        let members = [(vec![0], vec![]), (vec![1], vec![2]), (vec![2], vec![0])];
        let order = extract(3, [], [1], &[0, 1, 2], &[], |member, _| Ok(members[member].clone())).unwrap();
        // Read as 1, 2, 0, and placed as 1, 0, 2.
        assert_eq!(order.iter().map(super::Selected::read).collect::<Vec<_>>(), [0, 2, 1]);
        let mut storage = [Some(0), Some(1), Some(2)];
        assert_eq!(order.into_iter().map(|member| member.take(&mut storage)).collect::<Vec<_>>(), [1, 0, 2]);
    }

    #[test]
    fn overlapping_roots_issue_one_handle() {
        let order = extract(2, [], [1, 0, 1], &[0, 0], &[], |_, _| Ok((vec![0, 1], vec![]))).unwrap();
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

    #[test]
    fn forced_members_come_after_those_that_they_load() {
        // Both define a name that is only tentative storage so far. The first needs the second, which is loaded anyway, and a third.
        let members = [(vec![0], vec![1, 2]), (vec![1], vec![]), (vec![2], vec![])];
        let order = extract(3, [], [], &[0, 1, 2], &[0, 1], |member, _| Ok(members[member].clone())).unwrap();
        assert_eq!(order.iter().map(super::Selected::member).collect::<Vec<_>>(), [2, 0, 1]);
        assert_eq!(order.iter().map(super::Selected::read).collect::<Vec<_>>(), [1, 0, 2]);
    }
}
