//! What archive resolution learns from the symbols of a file.
use bald_archive_extract::IdState;
use bald_archive_providers::IdMemberOrder;
use bald_wasm_archive_lto::stubs::Waiting;
use bald_wasm_load_symbols::Symbols;
use bald_wasm_names::names::Names;
use bald_wasm_object::object::{Object, Symbol};
use bald_wasm_resolution::rows::{self, Numbers};
use bald_wasm_resolution::winner::{Rules, record_definition};
use hashbrown::{HashMap, HashSet};

pub type Slots<'a> = Option<Vec<Option<(&'a str, (usize, usize))>>>;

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

/// The numbers of names, and what is known of each.
pub struct Known<'a> {
    pub names: Names<'a>,
    pub native: IdState,
    pub needed: HashSet<usize>,
    pub waiting_stubs: Waiting,
    /// The definition of each name, unless they have to be recorded in order.
    pub slots: Slots<'a>,
    pub learned: Learned<'a>,
    /// How many of `Meeting::provided` had their turn.
    pub provided: usize,
}

/// A file, `object` in `objects`, whose names are met.
#[derive(Clone, Copy)]
pub struct Meeting<'x, 'a> {
    pub objects: &'x [Object<'a>],
    pub object: usize,
    pub stubs: &'x HashMap<String, Vec<String>>,
    pub record_lazy_data: bool,
    /// The names that members offer have the first numbers.
    pub lazy_names: usize,
    pub eager: usize,
    pub extraction: &'x IdMemberOrder,
    pub lazy_positions: &'x [usize],
    /// The numbers of the file's definitions, if its member offered exactly these.
    pub provided: Option<&'x [usize]>,
    pub rules: Rules<'x>,
}

/// Record the symbols of `meeting.object`.
pub fn record<'a>(symbols: &mut Symbols, meeting: &Meeting<'_, 'a>, known: &mut Known<'a>) -> anyhow::Result<()> {
    known.provided = 0;
    rows::record(known, symbols, meeting.objects, meeting.object, meeting)
}

/// Enter a definition into the table of definitions, while there is one.
/// Whether the name had one.
#[inline]
fn enter<'a>(slots: &mut Slots<'a>, id: usize, objects: &[Object<'a>], rules: Rules<'_>, at: (usize, usize)) -> bool {
    let (duplicate, clear) = match slots {
        Some(table) => {
            let duplicate = matches!(table.get(id), Some(Some(_)));
            (duplicate, record_definition(table, id, objects, rules, at).is_some())
        }
        None => return false,
    };
    if !clear {
        *slots = None;
    }
    duplicate
}

#[inline]
fn meet<'a>(learned: &mut Learned<'a>, symbol: &Symbol<'a>) {
    learned.ctors_used |= !symbol.local() && symbol.name == "__wasm_call_ctors";
}

impl<'a> Numbers<'a> for Meeting<'_, 'a> {
    type Known = Known<'a>;
    type Error = anyhow::Error;
    #[inline]
    fn reference(&self, known: &mut Known<'a>, symbol: &Symbol<'a>) -> anyhow::Result<usize> {
        meet(&mut known.learned, symbol);
        let id = known.names.intern(symbol.name);
        if symbol.weak() {
            if self.stubs.contains_key(symbol.name) {
                known.learned.weak_stubs.insert(id);
                known.waiting_stubs.note(&[id]);
            }
            let hidden_function = symbol.kind == 0 && symbol.flags & 4 != 0 && !self.lazy_positions.is_empty();
            if self.record_lazy_data && symbol.kind == 1 || hidden_function {
                known.learned.weak_data.push((id, symbol.name));
            }
        } else if known.native.reference(id)? {
            known.learned.referenced.push(id);
        }
        Ok(id)
    }
    #[inline]
    fn definition(
        &self,
        known: &mut Known<'a>,
        symbol: &Symbol<'a>,
        index: usize,
        discarded: bool,
    ) -> anyhow::Result<usize> {
        meet(&mut known.learned, symbol);
        if discarded {
            // It satisfies none of today's demands.
            return Ok(known.names.intern_input(symbol.name));
        }
        let id = match self.provided {
            Some(provided) => {
                let id = provided.get(known.provided).copied();
                known.provided += 1;
                id.ok_or_else(|| anyhow::anyhow!("archive provider list is incomplete"))?
            }
            None => {
                let id = known.names.intern_input(symbol.name);
                known.learned.ordered_exports |= symbol.flags & 0x20 != 0;
                // An unextracted lazy name keeps its insertion position when
                // this later native file defines it.
                if !known.learned.lazy_symbol_order && self.object < self.eager && id < self.lazy_names {
                    known.learned.lazy_symbol_order = (self.extraction.first_unselected_provider(&id))
                        .is_some_and(|member| self.lazy_positions[member] <= self.object);
                }
                known.native.add_definitions([id])?;
                known.needed.remove(&id);
                id
            }
        };
        known.learned.duplicate_definitions |=
            enter(&mut known.slots, id, self.objects, self.rules, (self.object, index));
        Ok(id)
    }
}
