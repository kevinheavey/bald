// Exercise the actual range planner and emitter with an object-local
// symbol table and a possible command override. Weak externals and COMDAT
// redirects are outside the initialization contract.
use super::{Comdat, IMAGE_SYM_ABSOLUTE, IMAGE_SYM_CLASS_EXTERNAL, InputSectionRef, Target};
use bald_pe_icf_types::{CandidateId, Node};

struct Definitions;
impl Definitions {
    fn get(&self, _: &[u8]) -> Option<&Target<'static>> {
        Some(&Target::Absolute(1 << 40))
    }
}
struct Par(bool);
// Two nodes produce one or two jobs. Keep the mutable output slices
// from the production split and visit the jobs in either order.
struct Jobs<T>(T, Option<T>);
impl<T> FromIterator<T> for Jobs<T> {
    fn from_iter<I: IntoIterator<Item = T>>(values: I) -> Self {
        let mut values = values.into_iter();
        let first = values.next().unwrap();
        let second = values.next();
        assert!(values.next().is_none());
        Self(first, second)
    }
}
impl Par {
    fn into_iter<T>(&self, Jobs(first, second): Jobs<T>) -> impl Iterator<Item = T> {
        let jobs = if self.0 { [second, Some(first)] } else { [Some(first), second] };
        jobs.into_iter().flatten()
    }
}
struct Output<'a>([Target<'a>; 3], usize);
impl<'a> Output<'a> {
    fn as_mut_slice(&mut self) -> &mut [Target<'a>] {
        &mut self.0[..self.1]
    }
}
struct Object {
    split: usize,
    repeat: bool,
    symbols: [Symbol; 3],
}
struct Symbol {
    section_number: i32,
    storage_class: u8,
    value: u32,
}
struct Reloc {
    symbol: SymbolId,
}
struct SymbolId(usize);
impl SymbolId {
    fn index(&self) -> usize {
        self.0
    }
}
impl Object {
    fn relocs(&self, section: usize) -> impl ExactSizeIterator<Item = Reloc> {
        let r = match section {
            0 => 0..self.split,
            2 => self.split..3,
            _ => panic!(),
        };
        r.map(|i| Reloc { symbol: SymbolId(if self.repeat && i == 1 { 0 } else { i }) })
    }
    fn weak_fallback_index(&self, _: SymbolId) -> Option<SymbolId> {
        None
    }
    fn symbol_name(&self, _: &Symbol) -> &'static [u8] {
        b""
    }
    fn is_droppable_section(&self, _: usize) -> bool {
        false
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
    let repeat = kani::any::<bool>();
    let nodes_per_job = 1 + usize::from(kani::any::<bool>());
    let objects = [Object {
        split,
        repeat,
        symbols: [0, 1, 2].map(|i| {
            kani::assume(referents[i] < 3);
            Symbol {
                section_number: 1 + i32::from(referents[i]),
                storage_class: if i == 1 { IMAGE_SYM_CLASS_EXTERNAL } else { 3 },
                value: values[i],
            }
        }),
    }];
    let overrides_inputs = kani::any::<bool>();
    let kept = [[true; 3]];
    let roles = [[None::<Comdat>; 3]];
    let definitions = Definitions;
    type Vec<T> = Jobs<T>;
    let mut targets = Output([Target::Absolute(0); 3], target_count);
    include!("emit.rs");
    let targets = targets.as_mut_slice();
    assert_eq!(targets.len(), target_count);
    for i in 0..target_count {
        let symbol = if repeat && i == 1 { 0 } else { i };
        if overrides_inputs && symbol == 1 {
            assert!(matches!(targets[i], Target::Absolute(value) if value == 1 << 40));
            continue;
        }
        let value = values[symbol];
        let expected = match referents[symbol] {
            0 => (true, 0, value),
            1 => (false, 1, value),
            _ => (true, 1, value),
        };
        let actual = match targets[i] {
            Target::Candidate(id, value) => Some((true, id, value)),
            Target::Section(section, value) => {
                assert_eq!(section.object().index(), 0);
                Some((false, section.section().index() as u32, value))
            }
            _ => None,
        };
        assert!(actual == Some(expected));
    }
    kani::cover!(!singleton && repeat && split == 1 && nodes_per_job == 2, "reuse across nodes");
    kani::cover!(
        !singleton && !repeat && !overrides_inputs && nodes_per_job == 2 && referents == [2, 2, 0] && values[0] != values[1],
        "same section, different values, then a different section"
    );
    kani::cover!(
        !singleton && !repeat && overrides_inputs && nodes_per_job == 2 && referents == [2, 2, 2],
        "external override between two references to the same section"
    );
    kani::cover!(singleton && target_count == 0, "singleton classes emit nothing");
    kani::cover!(
        !singleton && !repeat && reverse && nodes_per_job == 1 && split == 2 && referents == [2, 1, 0],
        "reverse completion with mixed references"
    );
    kani::cover!(!singleton && split == 1 && referents == [0, 0, 1], "one then two references");
}
