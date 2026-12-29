//! What archive resolution learns from the symbols of a file.
use bald_archive_extract::IdState;
use bald_archive_providers::IdMemberOrder;
use bald_wasm_archive_lto::stubs::Waiting;
use bald_wasm_names::names::Names;
use bald_wasm_object::object::{Object, Symbol};
use bald_wasm_resolution::rows::Numbers;
use bald_wasm_resolution::winner::{Rules, record_definition};
use hashbrown::{HashMap, HashSet};

type Slots<'a> = Option<Vec<Option<(&'a str, (usize, usize))>>>;

/// What all files so far say.
#[derive(Default)]
pub struct Learned<'a> {
    /// The names with strong references, once each.
    pub referenced: Vec<usize>,
    pub ctors_used: bool,
    pub weak_stubs: HashSet<usize>,
    /// Weak references to data, and to hidden functions while members are lazy.
    pub weak_data: Vec<(usize, &'a str)>,
    pub ordered_exports: bool,
    pub lazy_symbol_order: bool,
    pub duplicate_definitions: bool,
}

/// The names of a file, `object` in `objects`, as they are met.
pub struct Meeting<'x, 'a> {
    pub objects: &'x [Object<'a>],
    pub object: usize,
    pub names: &'x mut Names<'a>,
    pub native: &'x mut IdState,
    pub needed: &'x mut HashSet<usize>,
    pub stubs: &'x HashMap<String, Vec<String>>,
    pub waiting_stubs: &'x mut Waiting,
    pub record_lazy_data: bool,
    /// The names that members offer have the first numbers.
    pub lazy_names: usize,
    pub eager: usize,
    pub extraction: &'x IdMemberOrder,
    pub lazy_positions: &'x [usize],
    /// The numbers of the file's definitions, if its member offered exactly these.
    pub provided: Option<std::slice::Iter<'x, usize>>,
    pub slots: &'x mut Slots<'a>,
    pub learned: &'x mut Learned<'a>,
    pub rules: Rules<'x>,
}

impl<'a> Meeting<'_, 'a> {
    #[inline]
    fn meet(&mut self, symbol: &Symbol<'a>) {
        self.learned.ctors_used |= !symbol.local() && symbol.name == "__wasm_call_ctors";
    }
    /// Enter a definition into the table of definitions, while there is one.
    #[inline]
    fn define(&mut self, id: usize, index: usize) {
        if let Some(slots) = self.slots {
            self.learned.duplicate_definitions |= slots.get(id).is_some_and(Option::is_some);
            if record_definition(slots, id, self.objects, self.rules, (self.object, index)).is_none() {
                *self.slots = None;
            }
        }
    }
}

impl<'a> Numbers<'a> for Meeting<'_, 'a> {
    type Error = anyhow::Error;
    #[inline]
    fn reference(&mut self, symbol: &Symbol<'a>) -> anyhow::Result<usize> {
        self.meet(symbol);
        let id = self.names.intern(symbol.name);
        if symbol.weak() {
            if self.stubs.contains_key(symbol.name) {
                self.learned.weak_stubs.insert(id);
                self.waiting_stubs.note([id]);
            }
            let hidden_function = symbol.kind == 0 && symbol.flags & 4 != 0 && !self.lazy_positions.is_empty();
            if self.record_lazy_data && symbol.kind == 1 || hidden_function {
                self.learned.weak_data.push((id, symbol.name));
            }
        } else if self.native.reference(id)? {
            self.learned.referenced.push(id);
        }
        Ok(id)
    }
    #[inline]
    fn definition(&mut self, symbol: &Symbol<'a>, index: usize, discarded: bool) -> anyhow::Result<usize> {
        self.meet(symbol);
        if discarded {
            // It satisfies none of today's demands.
            return Ok(self.names.intern_input(symbol.name));
        }
        if let Some(provided) = &mut self.provided {
            let id = provided.next().copied();
            let id = id.ok_or_else(|| anyhow::anyhow!("archive provider list is incomplete"))?;
            self.define(id, index);
            return Ok(id);
        }
        let id = self.names.intern_input(symbol.name);
        self.learned.ordered_exports |= symbol.flags & 0x20 != 0;
        // An unextracted lazy name keeps its insertion position when this
        // later native file defines it.
        if !self.learned.lazy_symbol_order && self.object < self.eager && id < self.lazy_names {
            self.learned.lazy_symbol_order = (self.extraction.first_unselected_provider(&id))
                .is_some_and(|member| self.lazy_positions[member] <= self.object);
        }
        self.native.add_definitions([id])?;
        self.needed.remove(&id);
        self.define(id, index);
        Ok(id)
    }
}
