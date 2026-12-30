//! What each name of a PE link is defined as, before and after sections are collected.
use bald_pe_externals::referred::Referred;
use bald_pe_names::names::{IdItem, NameMap};
use bald_pe_write_types::InputSectionRef;

pub mod scan;

/// A definition's input identity survives GC; ICF supplies candidate IDs later.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Definition {
    Section(InputSectionRef, u32),
    Absolute(u64),
    Common,
    Alternatives(usize),
}

/// The only definitions that can participate in ICF after collection.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LiveDefinition {
    Section(InputSectionRef, u32),
    Absolute(u64),
}

impl Definition {
    #[inline]
    fn section(self) -> Option<InputSectionRef> {
        match self {
            Self::Section(input, _) => Some(input),
            Self::Absolute(_) | Self::Common | Self::Alternatives(_) => None,
        }
    }

    /// Remember another definition of the same name. Each name merges in input
    /// order. Keep only conflicting histories: GC prefers the first section,
    /// whereas ICF prefers the first surviving section or absolute, ignoring
    /// commons.
    fn add(&mut self, new: Self, alternatives: &mut Vec<Vec<Self>>) {
        if let Self::Alternatives(index) = *self {
            alternatives[index].push(new);
        } else {
            let index = alternatives.len();
            alternatives.push(vec![*self, new]);
            *self = Self::Alternatives(index);
        }
    }
}

pub struct Definitions<'a> {
    /// By name ID, given the link's table.
    pub names: NameMap<'a, Definition>,
    alternatives: Vec<Vec<Definition>>,
    /// The symbols that the sections kept refer to; not in a GNU link, which
    /// keeps some that nothing reached.
    pub referred: Option<Referred>,
}
/// Each object's definitions in symbol order.
type Groups<'a> = Vec<Vec<IdItem<'a, Definition>>>;

impl<'a> Definitions<'a> {
    pub fn from_groups(par: &bald_par::Par, groups: Groups<'a>, table: bald_coff::Names<'a>) -> Self {
        let alternatives = bald_par::Mutex::new(Vec::<Vec<Definition>>::new());
        let merge = |old: &mut Definition, new: Definition| {
            if *old != new {
                alternatives.with(|alternatives| old.add(new, alternatives));
            }
        };
        let names = match table {
            Some(table) => NameMap::from_groups_merging(par, groups, table, merge),
            // Then no item has an ID, and each has its name.
            None => {
                let named: Vec<Vec<_>> =
                    groups.iter().map(|group| group.iter().map(|item| (item.name, item.value)).collect()).collect();
                NameMap::from_groups(par, &named, merge)
            }
        };
        Self { names, alternatives: alternatives.into_inner(), referred: None }
    }

    #[inline]
    pub fn candidates<'s>(&'s self, definition: &'s Definition) -> &'s [Definition] {
        match definition {
            Definition::Alternatives(index) => &self.alternatives[*index],
            Definition::Section(..) | Definition::Absolute(_) | Definition::Common => std::slice::from_ref(definition),
        }
    }

    /// Forget the sections that define `name`.
    pub fn override_section(&mut self, name: &'a [u8]) {
        if self.names.contains_key(name) {
            self.names.insert(name, Definition::Common);
        }
    }

    #[inline]
    pub fn section(&self, definition: &Definition) -> Option<InputSectionRef> {
        self.candidates(definition).iter().find_map(|definition| definition.section())
    }

    pub fn into_icf<T: Copy + Send + Sync>(
        self,
        par: &bald_par::Par,
        kept: &[Vec<bool>],
        map: impl Fn(LiveDefinition) -> T + Sync,
    ) -> NameMap<'a, T> {
        let Self { names, alternatives, .. } = self;
        names.filter_map(par, |definition: Definition| {
            let candidates = match &definition {
                Definition::Alternatives(index) => alternatives[*index].as_slice(),
                Definition::Section(..) | Definition::Absolute(_) | Definition::Common => {
                    std::slice::from_ref(&definition)
                }
            };
            Self::first_live(candidates, kept).map(&map)
        })
    }

    /// What `name` means for ICF.
    pub fn icf(&self, name: &[u8], kept: &[Vec<bool>]) -> Option<LiveDefinition> {
        Self::first_live(self.candidates(self.names.get(name)?), kept)
    }

    fn first_live(candidates: &[Definition], kept: &[Vec<bool>]) -> Option<LiveDefinition> {
        let mut absolute = None;
        for &candidate in candidates {
            match candidate {
                Definition::Section(input, value) => {
                    if kept[input.object().index()][input.section().index()] {
                        return Some(LiveDefinition::Section(input, value));
                    }
                }
                Definition::Absolute(value) => {
                    absolute.get_or_insert(LiveDefinition::Absolute(value));
                }
                Definition::Common | Definition::Alternatives(_) => {}
            }
        }
        absolute
    }
}
