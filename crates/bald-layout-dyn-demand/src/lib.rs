#![forbid(clippy::pub_use)]
pub mod provided;
pub mod ranks;
use bald_input_types::{DsoId, GlobalId};
use bald_name_table::{KeyedMap, KeyedSet};
use rustc_hash::FxHashSet;
use std::cmp::Reverse;
use std::collections::BinaryHeap;

#[derive(Default)]
pub struct Demand {
    pub archive: bool,
    pub regular: bool,
    pub regular_diagnostic: bool,
    pub dso: bool,
    pub common: bool,
}
#[derive(Clone, Copy)]
pub enum RegularEvent<'link> {
    Demand(&'link [u8], bool),
    Definition(&'link [u8]),
    ScriptDefinition(&'link [u8]),
    WeakDefinition(&'link [u8]),
    CommonDefinition(&'link [u8]),
}
#[derive(Default)]
pub struct DemandState<'link> {
    pub dso_undefined_generation: usize,
    pub used_dsos: FxHashSet<DsoId>,
    /// The same libraries in the order in which they were kept.
    pub kept: Vec<DsoId>,
    pub direct_identities: Option<FxHashSet<DsoId>>,
    pub available_dsos: FxHashSet<DsoId>,
    pub unresolved: KeyedMap<&'link [u8], Demand>,
    pub strong_regular_defs: Option<KeyedSet<&'link [u8]>>,
    pub available_regular_defs: KeyedSet<&'link [u8]>,
    /// The names whose COMMON storage a kept library's data replaced, until a
    /// regular definition replaces that.
    pub replaced_commons: KeyedSet<&'link [u8]>,
    /// GNU LTO COMMON imports retain the provider selected by positional replay.
    pub common_providers: KeyedMap<&'link [u8], DsoId>,
    pub archive_order: Option<Vec<DsoId>>,
    pub provided: provided::Provided<'link>,
    /// The `name@@V` demands, listed once a kept library needs them.
    pub default_versions: Option<Vec<&'link [u8]>>,
}
#[derive(Default)]
pub struct RegularSchedule<'link> {
    pub events: Vec<(usize, RegularEvent<'link>)>,
    pub next: usize,
    pub scheduled_definitions: FxHashSet<GlobalId>,
    pub definitions: BinaryHeap<Reverse<(usize, GlobalId)>>,
}

impl<'link> DemandState<'link> {
    pub fn define_regular(&mut self, name: &'link [u8], strong: bool) {
        self.available_regular_defs.insert(name);
        if strong && let Some(definitions) = &mut self.strong_regular_defs {
            definitions.insert(name);
        }
        self.replaced_commons.remove(name);
        self.unresolved.remove(name);
    }

    pub fn forgive_dso_demands(&mut self, names: impl Iterator<Item = &'link [u8]>) {
        for name in names {
            if let Some(demand) = self.unresolved.get_mut(name) {
                demand.dso = false;
            }
        }
    }
    /// The demand for `name`, added if there is none. Once libraries are being
    /// kept, demands are added only here.
    pub fn demand(&mut self, name: &'link [u8]) -> &mut Demand {
        self.unresolved.entry(name).or_insert_with(|| {
            if let Some(versioned) = &mut self.default_versions
                && provided::default_version(name)
            {
                versioned.push(name);
            }
            Demand::default()
        })
    }
    pub fn dso_demand(&mut self, name: &'link [u8]) {
        let before = self.unresolved.len();
        self.demand(name).dso = true;
        self.dso_undefined_generation += self.unresolved.len() - before;
    }
}
