//! The resolved global table and its views. Consumers read and write globals
//! only through `GlobalRef` and `GlobalMut`, so the table's storage can
//! change shape without touching them.
use crate::{Definition, Global, LostCopy, StrongReference, UniqueState};
use bald_input_types::SymbolValue;
use rayon::prelude::*;

/// Every resolved global, indexed by `GlobalId`.
#[derive(Default)]
pub struct GlobalTable<'link> {
    records: Vec<Global<'link>>,
}

/// One global, read-only.
#[derive(Clone, Copy)]
pub struct GlobalRef<'a, 'link>(&'a Global<'link>);

/// One global, writable.
pub struct GlobalMut<'a, 'link>(&'a mut Global<'link>);

/// Methods that call the record's method of the same name.
macro_rules! delegate {
    ($(fn $name:ident(&self $(, $arg:ident: $ty:ty)*) -> $ret:ty;)*) => {
        $(#[inline] pub fn $name(&self $(, $arg: $ty)*) -> $ret { self.0.$name($($arg),*) })*
    };
}

/// Setters that call the record's method of the same name.
macro_rules! delegate_mut {
    ($(fn $name:ident(&mut self $(, $arg:ident: $ty:ty)*);)*) => {
        $(#[inline] pub fn $name(&mut self $(, $arg: $ty)*) { self.0.$name($($arg),*) })*
    };
}

macro_rules! getters {
    () => {
        delegate! {
            fn def(&self) -> Definition;
            fn def_for_prefetch(&self) -> &impl Sized;
            fn value_for_prefetch(&self) -> &impl Sized;
            fn resolution(&self) -> (Definition, SymbolValue, u8);
            fn symbol_value(&self) -> SymbolValue;
            fn rank(&self) -> u8;
            fn undef_type(&self) -> u8;
            fn tls(&self) -> u8;
            fn lost_copy(&self) -> LostCopy;
            fn version_alias(&self) -> bool;
            fn variant_cc(&self) -> bool;
            fn unique(&self) -> UniqueState;
            fn value(&self) -> Option<u64>;
            fn name(&self) -> &'link [u8];
            fn strong_ref(&self) -> Option<StrongReference>;
            fn is_undefined_weak(&self) -> bool;
            fn is_unbound_weak(&self) -> bool;
            fn strong_reference(&self) -> Option<StrongReference>;
            fn unresolved_binding(&self) -> u8;
            fn unresolved_type(&self) -> u8;
            fn archive_visibility(&self) -> Option<u8>;
            fn common_type(&self, lld: bool) -> u8;
            fn visibility(&self) -> u8;
            fn defined_info(&self, st_info: u8) -> u8;
        }
        /// A copy of the record, as `Global::undefined` and the setters build one.
        #[inline]
        pub fn to_record(&self) -> Global<'link> {
            *self.0
        }
    };
}

impl<'a, 'link> GlobalRef<'a, 'link> {
    getters!();
    /// A view of a record outside any table.
    #[inline]
    pub fn of(record: &'a Global<'link>) -> Self {
        Self(record)
    }
    #[inline]
    pub fn as_ref(&self) -> GlobalRef<'a, 'link> {
        *self
    }
}

impl<'a, 'link> GlobalMut<'a, 'link> {
    getters!();
    delegate_mut! {
        fn set_def(&mut self, def: Definition);
        fn set_resolution(&mut self, def: Definition, value: SymbolValue, rank: u8);
        fn set_symbol_value(&mut self, value: SymbolValue);
        fn set_rank(&mut self, rank: u8);
        fn set_undef_type(&mut self, undef_type: u8);
        fn set_visibility(&mut self, visibility: u8);
        fn set_tls(&mut self, tls: u8);
        fn set_lost_copy(&mut self, lost_copy: LostCopy);
        fn set_version_alias(&mut self, version_alias: bool);
        fn set_variant_cc(&mut self, variant_cc: bool);
        fn set_unique(&mut self, unique: UniqueState);
        fn set_name(&mut self, name: &'link [u8]);
        fn set_strong_ref(&mut self, reference: Option<StrongReference>);
        fn set_unresolved_type(&mut self, kind: u8);
        fn hide_archive(&mut self);
    }
    /// A writable view of a record outside any table.
    #[inline]
    pub fn of(record: &'a mut Global<'link>) -> Self {
        Self(record)
    }
    /// A read-only view of the same global.
    #[inline]
    pub fn as_ref(&self) -> GlobalRef<'_, 'link> {
        GlobalRef(self.0)
    }
    /// A shorter-lived writable view, to pass on while keeping this one.
    #[inline]
    pub fn reborrow(&mut self) -> GlobalMut<'_, 'link> {
        GlobalMut(self.0)
    }
    /// Replace the whole record.
    #[inline]
    pub fn set_record(&mut self, record: Global<'link>) {
        *self.0 = record;
    }
}

impl<'link> GlobalTable<'link> {
    pub fn with_capacity(capacity: usize) -> Self {
        Self { records: Vec::with_capacity(capacity) }
    }
    /// A table over records built in place (resolution's shard walk).
    pub fn from_records(records: Vec<Global<'link>>) -> Self {
        Self { records }
    }
    #[inline]
    pub fn len(&self) -> usize {
        self.records.len()
    }
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.records.is_empty()
    }
    /// This table's identity and length, for memo tables keyed by global.
    pub fn memo_identity(&self) -> (usize, usize) {
        (self.records.as_ptr() as usize, self.records.len())
    }
    pub fn capacity(&self) -> usize {
        self.records.capacity()
    }
    pub fn reserve(&mut self, additional: usize) {
        self.records.reserve(additional);
    }
    pub fn push(&mut self, record: Global<'link>) {
        self.records.push(record);
    }
    pub fn extend(&mut self, records: impl IntoIterator<Item = Global<'link>>) {
        self.records.extend(records);
    }
    /// The same globals in a newly allocated table of the same capacity
    /// (read back faster than the shard walks' scattered writes).
    pub fn fresh_copy(mut self) -> Self {
        let mut fresh = Vec::with_capacity(self.records.capacity());
        fresh.append(&mut self.records);
        Self { records: fresh }
    }
    pub fn clear(&mut self) {
        self.records.clear();
    }
    pub fn pop(&mut self) -> Option<Global<'link>> {
        self.records.pop()
    }
    pub fn truncate(&mut self, len: usize) {
        self.records.truncate(len);
    }
    /// Global `index`; panics past the end.
    #[inline]
    pub fn at(&self, index: usize) -> GlobalRef<'_, 'link> {
        GlobalRef(&self.records[index])
    }
    /// Global `index`, writable; panics past the end.
    #[inline]
    pub fn at_mut(&mut self, index: usize) -> GlobalMut<'_, 'link> {
        GlobalMut(&mut self.records[index])
    }
    #[inline]
    pub fn get(&self, index: usize) -> Option<GlobalRef<'_, 'link>> {
        self.records.get(index).map(GlobalRef)
    }
    #[inline]
    pub fn get_mut(&mut self, index: usize) -> Option<GlobalMut<'_, 'link>> {
        self.records.get_mut(index).map(GlobalMut)
    }
    pub fn last(&self) -> Option<GlobalRef<'_, 'link>> {
        self.records.last().map(GlobalRef)
    }
    pub fn iter(&self) -> impl DoubleEndedIterator<Item = GlobalRef<'_, 'link>> + ExactSizeIterator + Clone {
        self.records.iter().map(GlobalRef)
    }
    pub fn iter_mut(&mut self) -> impl DoubleEndedIterator<Item = GlobalMut<'_, 'link>> + ExactSizeIterator {
        self.records.iter_mut().map(GlobalMut)
    }
    pub fn par_iter(&self) -> impl IndexedParallelIterator<Item = GlobalRef<'_, 'link>> {
        self.records.par_iter().map(GlobalRef)
    }
    pub fn par_iter_mut(&mut self) -> impl IndexedParallelIterator<Item = GlobalMut<'_, 'link>> {
        self.records.par_iter_mut().map(GlobalMut)
    }
    /// Disjoint runs of `size` globals (the last shorter), writable in parallel.
    pub fn par_chunks_mut(&mut self, size: usize) -> impl IndexedParallelIterator<Item = GlobalsMut<'_, 'link>> {
        self.records.par_chunks_mut(size).map(|records| GlobalsMut { records })
    }
}

impl<'a, 'link> IntoIterator for &'a GlobalTable<'link> {
    type Item = GlobalRef<'a, 'link>;
    type IntoIter = std::iter::Map<std::slice::Iter<'a, Global<'link>>, fn(&'a Global<'link>) -> GlobalRef<'a, 'link>>;
    fn into_iter(self) -> Self::IntoIter {
        self.records.iter().map(GlobalRef)
    }
}

/// A run of globals, writable: one task's part of `par_chunks_mut`.
pub struct GlobalsMut<'a, 'link> {
    records: &'a mut [Global<'link>],
}

impl<'link> GlobalsMut<'_, 'link> {
    #[inline]
    pub fn len(&self) -> usize {
        self.records.len()
    }
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.records.is_empty()
    }
    #[inline]
    pub fn at(&self, index: usize) -> GlobalRef<'_, 'link> {
        GlobalRef(&self.records[index])
    }
    #[inline]
    pub fn get(&self, index: usize) -> Option<GlobalRef<'_, 'link>> {
        self.records.get(index).map(GlobalRef)
    }
    #[inline]
    pub fn at_mut(&mut self, index: usize) -> GlobalMut<'_, 'link> {
        GlobalMut(&mut self.records[index])
    }
    pub fn iter(&self) -> impl Iterator<Item = GlobalRef<'_, 'link>> {
        self.records.iter().map(GlobalRef)
    }
}
