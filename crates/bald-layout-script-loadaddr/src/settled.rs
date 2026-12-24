//! Load addresses kept between the queries of one layout pass. In a chain of
//! `AT(LOADADDR(previous) + SIZEOF(previous))`, each section asks for the last.
use bald_script_env::SectionRef;
use rustc_hash::{FxHashMap, FxHashSet};
use std::cell::{Cell, RefCell};

/// What an `AT` expression reads.
#[derive(Clone, Copy)]
pub enum Read<'a> {
    Symbol(&'a [u8]),
    Section(&'a [u8]),
    LoadAddress(&'a [u8]),
    Alignment(&'a [u8]),
    Output(usize),
}
/// Whether a read gives the same for the rest of the pass, but for changes to
/// a name that `Settled::forget` is told of.
pub type Fixed<'a> = dyn Fn(Read<'_>) -> bool + 'a;

/// The values of expressions, evaluated outside any section, that read only
/// what is fixed and have no effects.
#[derive(Default)]
pub struct Settled {
    values: RefCell<FxHashMap<super::Key, u64>>,
    names: RefCell<FxHashSet<Vec<u8>>>,
    paused: Cell<bool>,
}
impl Settled {
    /// The symbol or section `name` has a new value or place.
    pub fn forget(&self, name: &[u8]) {
        if self.names.borrow().contains(name) {
            self.values.borrow_mut().clear();
            self.names.borrow_mut().clear();
        }
    }
    /// Neither give nor take values, while a section is only partly placed.
    pub fn pause(&self, paused: bool) {
        self.paused.set(paused);
    }
    pub(super) fn get(&self, key: super::Key) -> Option<u64> {
        if self.paused.get() { None } else { self.values.borrow().get(&key).copied() }
    }
    pub(super) fn insert(&self, key: super::Key, value: u64) {
        if !self.paused.get() {
            self.values.borrow_mut().insert(key, value);
        }
    }
    /// Whether `read` is fixed. Its name is noted, for `forget`.
    pub(super) fn reads(&self, fixed: &Fixed<'_>, read: Read<'_>) -> bool {
        if self.paused.get() || !fixed(read) {
            return false;
        }
        if let Read::Symbol(name) | Read::Section(name) | Read::LoadAddress(name) | Read::Alignment(name) = read
            && !self.names.borrow().contains(name)
        {
            self.names.borrow_mut().insert(name.to_vec());
        }
        true
    }
    pub(super) fn reads_section(&self, fixed: &Fixed<'_>, section: &SectionRef) -> bool {
        match section {
            SectionRef::Output(index) => self.reads(fixed, Read::Output(*index as usize)),
            SectionRef::Name(name) => self.reads(fixed, Read::Section(name.as_bytes())),
            SectionRef::Undefined => true,
        }
    }
}
