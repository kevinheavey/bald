//! Register lazy names in input order and resolve loaded members immediately.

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

/// The names that members define, by ID. An ID is the place of the name's first definition.
struct Names<'a> {
    /// The first member that defines each name, or `usize::MAX`.
    definers: &'a [usize],
    defined: Vec<bool>,
    /// A bit for each name that will load its member once it is registered.
    pending: Vec<u64>,
    pulled: Vec<bool>,
}

impl Names<'_> {
    fn define(&mut self, names: impl IntoIterator<Item = usize>) {
        for id in names {
            self.defined[id] = true;
        }
    }

    /// The member that has to be loaded now for the name, if any.
    fn pull(&mut self, id: usize) -> Option<usize> {
        let member = self.definers[id];
        if self.defined[id] || member == usize::MAX || self.pulled[member] {
            return None;
        }
        self.pulled[member] = true;
        Some(member)
    }

    /// The same for a reference while the names up to `registered` are known.
    /// Another name loads its member later.
    fn refer(&mut self, id: usize, registered: usize) -> Option<usize> {
        if id <= registered {
            return self.pull(id);
        }
        self.wait(id);
        None
    }

    fn wait(&mut self, id: usize) {
        self.pending[id / 64] |= 1 << (id % 64);
    }

    /// Register names until one loads a member. Skip entire unused words,
    /// including large archives with only a few needed members.
    fn register(&mut self, word: &mut usize) -> Option<(usize, usize)> {
        while *word < self.pending.len() {
            let bits = self.pending[*word];
            if bits == 0 {
                *word += 1;
                continue;
            }
            self.pending[*word] = bits & (bits - 1);
            let id = *word * 64 + bits.trailing_zeros() as usize;
            if let Some(member) = self.pull(id) {
                return Some((member, id));
            }
        }
        None
    }
}

/// What to select from. Each name has an ID, in the order of first definitions.
pub struct Inputs<'a> {
    /// The first member that defines each name, or `usize::MAX`.
    pub definers: &'a [usize],
    /// The names that each member refers to.
    pub undefined: &'a [Vec<usize>],
    /// Members to load first, whatever refers to them. They come after the
    /// whole command line, so all their references load members at once.
    pub forced: &'a [usize],
}

struct Walk<'a, F, L> {
    undefined: &'a [Vec<usize>],
    defined: F,
    loaded: L,
    names: Names<'a>,
    /// Loaded members whose references aren't all done, and how many are.
    stack: Vec<(Selected, usize)>,
    read: usize,
    ordered: Vec<Selected>,
}

impl<D: IntoIterator<Item = usize>, F: Fn(usize) -> D, L: FnMut(usize, Option<usize>)> Walk<'_, F, L> {
    fn load(&mut self, member: usize, reason: Option<usize>) {
        (self.loaded)(member, reason);
        self.names.define((self.defined)(member));
        self.stack.push((Selected { member, read: self.read }, 0));
        self.read += 1;
    }

    /// Load what the references of the loaded members ask for, with the names
    /// up to `registered`.
    fn follow(&mut self, registered: usize) {
        while let Some((selected, next)) = self.stack.last_mut() {
            let references = &self.undefined[selected.member];
            if *next == references.len() {
                self.ordered.push(self.stack.pop().unwrap().0);
                continue;
            }
            let id = references[*next];
            *next += 1;
            if let Some(member) = self.names.refer(id, registered) {
                self.load(member, Some(id));
            }
        }
    }
}

/// The members to load, in the order in which ld64.lld places them: each after
/// those that its references load. `eager` are the names defined before, and
/// `roots` those that something refers to. `defined` gives the names that a
/// member defines. `loaded` gets each member at once, and the name that it is
/// loaded for.
pub fn extract<D: IntoIterator<Item = usize>>(
    input: &Inputs<'_>,
    eager: impl IntoIterator<Item = usize>,
    roots: impl IntoIterator<Item = usize>,
    defined: impl Fn(usize) -> D,
    loaded: impl FnMut(usize, Option<usize>),
) -> Vec<Selected> {
    let count = input.definers.len();
    let mut names = Names {
        definers: input.definers,
        defined: vec![false; count],
        pending: vec![0; count.div_ceil(64)],
        pulled: vec![false; input.undefined.len()],
    };
    names.define(eager);
    for id in roots {
        names.wait(id);
    }
    // None of them is loaded for a reference of another.
    for &member in input.forced {
        names.pulled[member] = true;
    }
    let mut walk =
        Walk { undefined: input.undefined, defined, loaded, names, stack: Vec::new(), read: 0, ordered: Vec::new() };
    for &member in input.forced {
        walk.load(member, None);
        walk.follow(usize::MAX);
    }
    let mut word = 0;
    while let Some((member, id)) = walk.names.register(&mut word) {
        walk.load(member, Some(id));
        // The names registered so far are those up to this one.
        walk.follow(id);
    }
    walk.ordered
}

#[cfg(test)]
mod tests {
    use super::{Inputs, Selected, extract};

    /// `members` has what each defines and what it refers to.
    fn placed(
        definers: &[usize],
        roots: &[usize],
        forced: &[usize],
        members: &[(Vec<usize>, Vec<usize>)],
    ) -> Vec<Selected> {
        let undefined: Vec<_> = members.iter().map(|(_, undefined)| undefined.clone()).collect();
        let input = Inputs { definers, undefined: &undefined, forced };
        let mut loaded = Vec::new();
        let order = extract(
            &input,
            [],
            roots.iter().copied(),
            |member| members[member].0.clone(),
            |member, _| loaded.push(member),
        );
        for selected in &order {
            assert_eq!(loaded[selected.read()], selected.member());
        }
        order
    }

    /// The members in the order of loading.
    fn selected(definers: &[usize], roots: &[usize], members: &[(Vec<usize>, Vec<usize>)]) -> Vec<usize> {
        let mut order = placed(definers, roots, &[], members);
        order.sort_by_key(Selected::read);
        order.iter().map(Selected::member).collect()
    }

    #[test]
    fn immediate_recursive_loads_finish_before_the_requesting_member() {
        let members = [(vec![0], vec![]), (vec![1], vec![2]), (vec![2], vec![0])];
        let order = placed(&[0, 1, 2], &[1], &[], &members);
        // Read as 1, 2, 0, and placed as 1, 0, 2.
        assert_eq!(order.iter().map(Selected::read).collect::<Vec<_>>(), [0, 2, 1]);
        let mut storage = [Some(0), Some(1), Some(2)];
        assert_eq!(order.into_iter().map(|member| member.take(&mut storage)).collect::<Vec<_>>(), [1, 0, 2]);
    }

    #[test]
    fn overlapping_roots_issue_one_handle() {
        let order = placed(&[0, 0], &[1, 0, 1], &[], &[(vec![0, 1], vec![])]);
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
        let order = placed(&[0, 1, 2], &[], &[0, 1], &members);
        assert_eq!(order.iter().map(Selected::member).collect::<Vec<_>>(), [2, 0, 1]);
        assert_eq!(order.iter().map(Selected::read).collect::<Vec<_>>(), [1, 0, 2]);
    }
}
