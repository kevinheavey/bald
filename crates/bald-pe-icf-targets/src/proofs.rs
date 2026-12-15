// Exercise the actual range planner and emitter with an object-local
// symbol table. Definitions, weak externals and COMDAT redirects are
// outside the initialization contract.
use super::{Comdat, IMAGE_SYM_ABSOLUTE, IMAGE_SYM_CLASS_EXTERNAL, InputSectionRef, Target};
use bald_pe_icf_types::{CandidateId, Node};
use std::cell::Cell;
struct Definitions;
impl Definitions {
    fn get(&self, _: &[u8]) -> Option<&Target<'static>> {
        None
    }
}
struct Par(bool);
impl Par {
    fn iter<'a>(&self, nodes: &'a [Node<'a>]) -> Jobs<'a> {
        Jobs(nodes, self.0)
    }
}
struct Jobs<'a>(&'a [Node<'a>], bool);
impl<'a> Jobs<'a> {
    fn with_min_len(self, _: usize) -> std::array::IntoIter<&'a Node<'a>, 2> {
        let [a, b] = if self.1 { [1, 0] } else { [0, 1] };
        [&self.0[a], &self.0[b]].into_iter()
    }
}
struct Object {
    split: usize,
    symbols: [Symbol; 3],
}
struct Symbol {
    section_number: i32,
    storage_class: u8,
    value: u32,
}
struct Reloc {
    symbol: Id,
}
struct Id(usize);
impl Id {
    fn index(&self) -> usize {
        self.0
    }
}
impl Object {
    fn relocs(&self, section: usize) -> impl Iterator<Item = Reloc> {
        let r = match section {
            0 => 0..self.split,
            2 => self.split..3,
            _ => panic!(),
        };
        r.map(|i| Reloc { symbol: Id(i) })
    }
    fn weak_fallback_index(&self, _: Id) -> Option<Id> {
        None
    }
    fn symbol_name(&self, _: &Symbol) -> &'static [u8] {
        b""
    }
    fn is_droppable_section(&self, _: usize) -> bool {
        false
    }
}

// Track the number of writes at the assume_init boundary, even when
// two relocations have identical targets.
// Observe the production writer's exact index, variant and payload
// without allocating its backing buffer.
type Observed = (bool, u32, u32);
struct UninitVec {
    entries: [Cell<Option<Observed>>; 3],
    len: usize,
}
impl UninitVec {
    fn new(len: usize) -> Self {
        assert!(len == 0 || len == 3);
        Self { entries: [const { Cell::new(None) }; 3], len }
    }
    fn writer(&self) -> &Self {
        self
    }
    unsafe fn write(&self, at: usize, target: Target<'_>) {
        assert!(at < self.len);
        let observed = match target {
            Target::Candidate(id, value) => (true, id, value),
            Target::Section(input, value) => {
                assert!(input.object().index() == 0);
                (false, input.section().index() as u32, value)
            }
            _ => panic!(),
        };
        assert!(self.entries[at].replace(Some(observed)).is_none());
    }
    unsafe fn assume_init(self) -> [Option<Observed>; 3] {
        for i in 0..3 {
            assert!(self.entries[i].get().is_some() == (i < self.len));
        }
        self.entries.map(Cell::into_inner)
    }
}

#[kani::proof]
#[kani::unwind(4)]
fn target_ranges_match_relocation_ordinals() {
    let singleton = kani::any::<bool>();
    let split = 1 + usize::from(kani::any::<bool>());
    let reverse = kani::any::<bool>();
    let par = Par(reverse);
    let classes = [0u32, u32::from(singleton)];
    let ids =
        [[CandidateId::range(0, 1).next().unwrap().1, CandidateId::ABSENT, CandidateId::range(1, 2).next().unwrap().1]];
    let input = |i| InputSectionRef::from_indices_unchecked(0, i);
    let mut storage = [
        Node { input: input(0), targets: 0..split, children: vec![] },
        Node { input: input(2), targets: 0..3 - split, children: vec![] },
    ];
    let nodes = &mut &mut storage[..];
    let mut sizes = [0u32; 2];
    let mut target_count = 0;
    let section_target = include!("ranges.rs");
    assert!(target_count == if singleton { 0 } else { 3 });
    assert!(nodes[0].targets == if singleton { 0..0 } else { 0..split });
    assert!(nodes[1].targets == if singleton { 0..0 } else { split..3 });
    let referents: [u8; 3] = kani::any();
    let values: [u32; 3] = kani::any();
    let objects = [Object {
        split,
        symbols: [0, 1, 2].map(|i| {
            kani::assume(referents[i] < 3);
            Symbol { section_number: 1 + i32::from(referents[i]), storage_class: 3, value: values[i] }
        }),
    }];
    let overrides_inputs = false;
    let kept = [[true; 3]];
    let roles = [[None::<Comdat>; 3]];
    let definitions = Definitions;
    let targets = UninitVec::new(target_count);
    let writer = targets.writer();
    include!("emit.rs");
    // SAFETY: each relocation range has been initialized above.
    let targets = unsafe { targets.assume_init() };
    for i in 0..target_count {
        let expected = match referents[i] {
            0 => (true, 0, values[i]),
            1 => (false, 1, values[i]),
            _ => (true, 1, values[i]),
        };
        assert!(targets[i] == Some(expected));
    }
    kani::cover!(singleton && target_count == 0, "singleton classes emit nothing");
    kani::cover!(
        !singleton && reverse && split == 2 && referents == [2, 1, 0],
        "reverse completion with mixed references"
    );
    kani::cover!(!singleton && split == 1 && referents == [0, 0, 1], "one then two references");
}
