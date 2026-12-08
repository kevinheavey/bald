//! The resolved global table and its views. The table keeps each field of
//! every global in a column of its own (struct of arrays), so a pass that
//! reads definitions streams 24 bytes a global, not a whole record. Consumers
//! read and write globals only through `GlobalRef` and `GlobalMut`.
use bald_elf_types::STT_NOTYPE;
use bald_elf_types::{STB_GLOBAL, STB_WEAK};
use bald_global_name::NamePtr;
use bald_global_record::{
    Definition, LostCopy, RANK_STRONG, RANK_UNDEF, RANK_WEAK, StrongReference, TLS_COMMON, UniqueState,
    merge_visibility,
};
use bald_input_types::{FileId, SymbolValue};
use rayon::prelude::*;

/// One global's binding state, a table column of its own (8 bytes).
#[derive(Clone, Copy)]
pub struct State {
    pub(crate) rank: u8,
    /// Low nibble: ELF type. Bits 4–6: archive visibility; bit 7: settled IR COMMON provider.
    pub(crate) undef_type: u8,
    /// Merged ELF visibility; non-default undefined symbols cannot bind dynamically.
    pub(crate) visibility: u8,
    /// `TLS_*` reference/definition bits used to refuse mismatched addressing models.
    pub(crate) tls: u8,
    /// Definition discarded with COMDAT; weak losses affect only their own references.
    pub(crate) lost_copy: LostCopy,
    /// Redundant spelling folded into a canonical version.
    pub(crate) version_alias: bool,
    /// AArch64 variant PCS / RISC-V variant calling convention.
    pub(crate) variant_cc: bool,
    /// LLD UNIQUE winner or losing-definition history.
    pub(crate) unique: UniqueState,
    /// Origin of a non-weak undefined reference, if one was seen, as
    /// `strong_ref()` encodes it: 0 none, 1 forced, 2 expression, else file + 3.
    pub(crate) strong: u32,
}
const _: [(); 12] = [(); std::mem::size_of::<State>()];

/// A global's name, as `bald_global_name::NamePtr::new` splits it.
#[derive(Clone, Copy)]
pub struct Name<'link> {
    pub(crate) start: bald_global_name::NamePtr<'link>,
    pub(crate) len: u32,
}

/// One global as a row: what `GlobalTable::push` takes and `to_record`
/// gives back. The table keeps each field in its own column.
#[derive(Clone, Copy)]
pub struct Global<'link> {
    pub(crate) def: Definition,
    /// Absolute address, filled in after layout.
    pub(crate) value: SymbolValue,
    pub(crate) state: State,
    pub(crate) name: Name<'link>,
}

/// Every resolved global, indexed by `GlobalId`.
#[derive(Default)]
pub struct GlobalTable<'link> {
    defs: Vec<Definition>,
    values: Vec<SymbolValue>,
    states: Vec<State>,
    name_starts: Vec<NamePtr<'link>>,
    name_lens: Vec<u32>,
}

/// One global, read-only.
#[derive(Clone, Copy)]
pub struct GlobalRef<'a, 'link> {
    def: &'a Definition,
    value: &'a SymbolValue,
    state: &'a State,
    name_start: &'a NamePtr<'link>,
    name_len: &'a u32,
}

/// One global, writable.
pub struct GlobalMut<'a, 'link> {
    def: &'a mut Definition,
    value: &'a mut SymbolValue,
    state: &'a mut State,
    name_start: &'a mut NamePtr<'link>,
    name_len: &'a mut u32,
}

impl<'a, 'link> GlobalRef<'a, 'link> {
    /// A view of a row outside any table.
    #[inline]
    pub fn of(row: &'a Global<'link>) -> Self {
        Self {
            def: &row.def,
            value: &row.value,
            state: &row.state,
            name_start: &row.name.start,
            name_len: &row.name.len,
        }
    }
    #[inline]
    pub fn as_ref(&self) -> GlobalRef<'a, 'link> {
        *self
    }
    #[inline]
    pub fn def(&self) -> Definition {
        *self.def
    }
    /// Where `def` reads from, as a prefetch target only.
    #[inline]
    pub fn def_for_prefetch(&self) -> &'a impl Sized {
        self.def
    }
    /// Where `symbol_value` reads from, as a prefetch target only.
    #[inline]
    pub fn value_for_prefetch(&self) -> &'a impl Sized {
        self.value
    }
    /// The definition, value and rank an alias of this global takes.
    #[inline]
    pub fn resolution(&self) -> (Definition, SymbolValue, u8) {
        (*self.def, *self.value, self.state.rank)
    }
    #[inline]
    pub fn symbol_value(&self) -> SymbolValue {
        *self.value
    }
    #[inline]
    pub fn rank(&self) -> u8 {
        self.state.rank
    }
    #[inline]
    pub fn undef_type(&self) -> u8 {
        self.state.undef_type
    }
    #[inline]
    pub fn tls(&self) -> u8 {
        self.state.tls
    }
    #[inline]
    pub fn lost_copy(&self) -> LostCopy {
        self.state.lost_copy
    }
    #[inline]
    pub fn version_alias(&self) -> bool {
        self.state.version_alias
    }
    #[inline]
    pub fn variant_cc(&self) -> bool {
        self.state.variant_cc
    }
    #[inline]
    pub fn unique(&self) -> UniqueState {
        self.state.unique
    }
    #[inline]
    pub fn visibility(&self) -> u8 {
        self.state.visibility
    }
    #[inline]
    pub fn value(&self) -> Option<u64> {
        (!matches!(self.def, Definition::DeferredUndef)).then(|| self.value.resolved_value())
    }
    #[inline]
    pub fn name(&self) -> &'link [u8] {
        // SAFETY: the pair was produced together by `NamePtr::new`.
        unsafe { self.name_start.get(*self.name_len) }
    }
    #[inline]
    pub fn strong_ref(&self) -> Option<StrongReference> {
        match self.state.strong {
            0 => None,
            1 => Some(StrongReference::Forced),
            2 => Some(StrongReference::Expression),
            file => Some(StrongReference::File(FileId::from_u32(file - 3))),
        }
    }
    #[inline]
    pub fn is_undefined_weak(&self) -> bool {
        match self.def {
            Definition::WeakUndef => true,
            Definition::Dynamic { weak: true, .. } => self.value.resolved_value() == 0,
            Definition::Section(_)
            | Definition::Common { .. }
            | Definition::LinkerDefined
            | Definition::Absolute { .. }
            | Definition::DeferredUndef
            | Definition::Dynamic { .. }
            | Definition::DiscardedCommon { .. } => false,
        }
    }
    /// A genuinely weak unresolved target, excluding waived strong references.
    #[inline]
    pub fn is_unbound_weak(&self) -> bool {
        self.strong_ref().is_none() && self.is_undefined_weak()
    }
    /// Earliest strong input or forced reference, for positional DSO selection.
    pub fn strong_reference(&self) -> Option<StrongReference> {
        self.strong_ref()
    }
    /// Binding preserved for a definition lost during COMDAT selection.
    pub fn unresolved_binding(&self) -> u8 {
        if self.state.lost_copy == LostCopy::Unique {
            bald_elf_types::STB_GNU_UNIQUE
        } else if self.strong_ref().is_some() {
            STB_GLOBAL
        } else {
            STB_WEAK
        }
    }
    pub fn unresolved_type(&self) -> u8 {
        self.state.undef_type & 15
    }
    pub fn archive_visibility(&self) -> Option<u8> {
        (self.state.undef_type & 0x40 != 0).then_some((self.state.undef_type >> 4) & 3)
    }
    /// LLD preserves STT_COMMON even after allocating the tentative definition.
    #[inline]
    pub fn common_type(&self, lld: bool) -> u8 {
        if self.state.tls & TLS_COMMON != 0 {
            bald_elf_types::STT_TLS
        } else if lld && self.unresolved_type() == bald_elf_types::STT_COMMON {
            bald_elf_types::STT_COMMON
        } else {
            bald_elf_types::STT_OBJECT
        }
    }
    /// The `st_info` this global writes for its defining symbol's: a
    /// `--defsym` alias of a weak definition, the one strong global a weak
    /// symbol defines, is GLOBAL, as in GNU ld and lld.
    pub fn defined_info(&self, st_info: u8) -> u8 {
        match (self.state.rank, st_info >> 4) {
            (RANK_WEAK, STB_GLOBAL) => (STB_WEAK << 4) | (st_info & 0xf),
            (RANK_STRONG, STB_WEAK) => (STB_GLOBAL << 4) | (st_info & 0xf),
            _ => st_info,
        }
    }
    /// A copy of the global as a row.
    #[inline]
    pub fn to_record(&self) -> Global<'link> {
        Global {
            def: *self.def,
            value: *self.value,
            state: *self.state,
            name: Name { start: *self.name_start, len: *self.name_len },
        }
    }
}

/// Getters that read through a read-only view of the same global.
macro_rules! read_through {
    ($view:ident; $(fn $name:ident(&self $(, $arg:ident: $ty:ty)*) -> $ret:ty;)*) => {
        $(#[inline] pub fn $name(&self $(, $arg: $ty)*) -> $ret { self.$view().$name($($arg),*) })*
    };
}

/// The getters, for a type with a method giving its read-only view.
macro_rules! getters_via {
    ($view:ident) => {
        $crate::read_through! { $view;
            fn def(&self) -> Definition;
            fn resolution(&self) -> (Definition, SymbolValue, u8);
            fn symbol_value(&self) -> SymbolValue;
            fn rank(&self) -> u8;
            fn undef_type(&self) -> u8;
            fn tls(&self) -> u8;
            fn lost_copy(&self) -> LostCopy;
            fn version_alias(&self) -> bool;
            fn variant_cc(&self) -> bool;
            fn unique(&self) -> UniqueState;
            fn visibility(&self) -> u8;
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
            fn defined_info(&self, st_info: u8) -> u8;
            fn to_record(&self) -> Global<'link>;
        }
    };
}

/// Setters that write through a writable view of the same global.
macro_rules! write_through {
    ($view:ident; $(fn $name:ident(&mut self $(, $arg:ident: $ty:ty)*);)*) => {
        $(#[inline] pub fn $name(&mut self $(, $arg: $ty)*) { self.$view().$name($($arg),*) })*
    };
}

/// The accessors of a row (`Global`), through views of its own fields.
macro_rules! row_accessors {
    () => {
        $crate::getters_via!(view);
        $crate::write_through! { view_mut;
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
    };
}
pub(crate) use {getters_via, read_through, write_through};

impl<'a, 'link> GlobalMut<'a, 'link> {
    getters_via!(as_ref);
    /// A writable view of a row outside any table.
    #[inline]
    pub fn of(row: &'a mut Global<'link>) -> Self {
        Self {
            def: &mut row.def,
            value: &mut row.value,
            state: &mut row.state,
            name_start: &mut row.name.start,
            name_len: &mut row.name.len,
        }
    }
    /// A read-only view of the same global.
    #[inline]
    pub fn as_ref(&self) -> GlobalRef<'_, 'link> {
        GlobalRef {
            def: self.def,
            value: self.value,
            state: self.state,
            name_start: self.name_start,
            name_len: self.name_len,
        }
    }
    /// A shorter-lived writable view, to pass on while keeping this one.
    #[inline]
    pub fn reborrow(&mut self) -> GlobalMut<'_, 'link> {
        GlobalMut {
            def: self.def,
            value: self.value,
            state: self.state,
            name_start: self.name_start,
            name_len: self.name_len,
        }
    }
    #[inline]
    pub fn def_for_prefetch(&self) -> &impl Sized {
        &*self.def
    }
    #[inline]
    pub fn value_for_prefetch(&self) -> &impl Sized {
        &*self.value
    }
    #[inline]
    pub fn set_def(&mut self, def: Definition) {
        *self.def = def;
    }
    /// Take another global's definition, value and rank (an alias's binding).
    #[inline]
    pub fn set_resolution(&mut self, def: Definition, value: SymbolValue, rank: u8) {
        (*self.def, *self.value, self.state.rank) = (def, value, rank);
    }
    #[inline]
    pub fn set_symbol_value(&mut self, value: SymbolValue) {
        *self.value = value;
    }
    #[inline]
    pub fn set_rank(&mut self, rank: u8) {
        self.state.rank = rank;
    }
    #[inline]
    pub fn set_undef_type(&mut self, undef_type: u8) {
        self.state.undef_type = undef_type;
    }
    #[inline]
    pub fn set_visibility(&mut self, visibility: u8) {
        self.state.visibility = visibility;
    }
    #[inline]
    pub fn set_tls(&mut self, tls: u8) {
        self.state.tls = tls;
    }
    #[inline]
    pub fn set_lost_copy(&mut self, lost_copy: LostCopy) {
        self.state.lost_copy = lost_copy;
    }
    #[inline]
    pub fn set_version_alias(&mut self, version_alias: bool) {
        self.state.version_alias = version_alias;
    }
    #[inline]
    pub fn set_variant_cc(&mut self, variant_cc: bool) {
        self.state.variant_cc = variant_cc;
    }
    #[inline]
    pub fn set_unique(&mut self, unique: UniqueState) {
        self.state.unique = unique;
    }
    #[inline]
    pub fn set_name(&mut self, name: &'link [u8]) {
        let (start, len) = bald_global_name::NamePtr::new(name);
        (*self.name_start, *self.name_len) = (start, len);
    }
    #[inline]
    pub fn set_strong_ref(&mut self, reference: Option<StrongReference>) {
        self.state.strong = match reference {
            None => 0,
            Some(StrongReference::Forced) => 1,
            Some(StrongReference::Expression) => 2,
            Some(StrongReference::File(file)) => file.get().checked_add(3).expect("input file index overflow"),
        };
    }
    pub fn set_unresolved_type(&mut self, kind: u8) {
        self.state.undef_type = (self.state.undef_type & 0xf0) | (kind & 15);
    }
    /// LLD excludes archives by locality, without changing published visibility.
    pub fn hide_archive(&mut self) {
        if self.state.undef_type & 0x40 == 0 {
            self.state.undef_type |= 0x40 | ((self.state.visibility & 3) << 4);
        }
        self.state.visibility = merge_visibility(self.state.visibility, 2);
    }
    /// Replace the whole global.
    #[inline]
    pub fn set_record(&mut self, row: Global<'link>) {
        (*self.def, *self.value, *self.state, *self.name_start, *self.name_len) =
            (row.def, row.value, row.state, row.name.start, row.name.len);
    }
}

/// Iterates a table's globals in order.
#[derive(Clone)]
pub struct Iter<'a, 'link> {
    table: &'a GlobalTable<'link>,
    range: std::ops::Range<usize>,
}

impl<'a, 'link> Iterator for Iter<'a, 'link> {
    type Item = GlobalRef<'a, 'link>;
    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        self.range.next().map(|index| self.table.at(index))
    }
    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.range.size_hint()
    }
}
impl DoubleEndedIterator for Iter<'_, '_> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        self.range.next_back().map(|index| self.table.at(index))
    }
}
impl ExactSizeIterator for Iter<'_, '_> {}

impl<'a, 'link> IntoIterator for &'a GlobalTable<'link> {
    type Item = GlobalRef<'a, 'link>;
    type IntoIter = Iter<'a, 'link>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<'link> GlobalTable<'link> {
    pub fn with_capacity(capacity: usize) -> Self {
        let mut table = Self::default();
        table.reserve(capacity);
        table
    }
    /// A table over rows.
    pub fn from_records(rows: Vec<Global<'link>>) -> Self {
        let mut table = Self::with_capacity(rows.capacity());
        table.extend(rows);
        table
    }
    #[inline]
    pub fn len(&self) -> usize {
        self.defs.len()
    }
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.defs.is_empty()
    }
    /// This table's identity and length, for memo tables keyed by global.
    pub fn memo_identity(&self) -> (usize, usize) {
        (self.defs.as_ptr() as usize, self.defs.len())
    }
    pub fn capacity(&self) -> usize {
        self.defs.capacity()
    }
    pub fn reserve(&mut self, additional: usize) {
        self.defs.reserve(additional);
        self.values.reserve(additional);
        self.states.reserve(additional);
        self.name_starts.reserve(additional);
        self.name_lens.reserve(additional);
    }
    pub fn push(&mut self, row: Global<'link>) {
        self.defs.push(row.def);
        self.values.push(row.value);
        self.states.push(row.state);
        self.name_starts.push(row.name.start);
        self.name_lens.push(row.name.len);
    }
    pub fn extend(&mut self, rows: impl IntoIterator<Item = Global<'link>>) {
        for row in rows {
            self.push(row);
        }
    }
    /// The same globals in newly allocated columns of the same capacity
    /// (read back faster than the shard walks' scattered writes).
    pub fn fresh_copy(self) -> Self {
        fn fresh<T>(mut column: Vec<T>) -> Vec<T> {
            let mut copy = Vec::with_capacity(column.capacity());
            copy.append(&mut column);
            copy
        }
        Self {
            defs: fresh(self.defs),
            values: fresh(self.values),
            states: fresh(self.states),
            name_starts: fresh(self.name_starts),
            name_lens: fresh(self.name_lens),
        }
    }
    pub fn clear(&mut self) {
        self.truncate(0);
    }
    pub fn pop(&mut self) -> Option<Global<'link>> {
        let row = self.last()?.to_record();
        self.truncate(self.len() - 1);
        Some(row)
    }
    pub fn truncate(&mut self, len: usize) {
        self.defs.truncate(len);
        self.values.truncate(len);
        self.states.truncate(len);
        self.name_starts.truncate(len);
        self.name_lens.truncate(len);
    }
    /// Global `index`; panics past the end.
    #[inline]
    pub fn at(&self, index: usize) -> GlobalRef<'_, 'link> {
        let def = &self.defs[index];
        // SAFETY: every column has the definitions' length, checked above.
        unsafe {
            GlobalRef {
                def,
                value: self.values.get_unchecked(index),
                state: self.states.get_unchecked(index),
                name_start: self.name_starts.get_unchecked(index),
                name_len: self.name_lens.get_unchecked(index),
            }
        }
    }
    /// Global `index`, writable; panics past the end.
    #[inline]
    pub fn at_mut(&mut self, index: usize) -> GlobalMut<'_, 'link> {
        let def = &mut self.defs[index];
        // SAFETY: every column has the definitions' length, checked above.
        unsafe {
            GlobalMut {
                def,
                value: self.values.get_unchecked_mut(index),
                state: self.states.get_unchecked_mut(index),
                name_start: self.name_starts.get_unchecked_mut(index),
                name_len: self.name_lens.get_unchecked_mut(index),
            }
        }
    }
    #[inline]
    pub fn get(&self, index: usize) -> Option<GlobalRef<'_, 'link>> {
        (index < self.len()).then(|| self.at(index))
    }
    #[inline]
    pub fn get_mut(&mut self, index: usize) -> Option<GlobalMut<'_, 'link>> {
        (index < self.len()).then(|| self.at_mut(index))
    }
    pub fn last(&self) -> Option<GlobalRef<'_, 'link>> {
        self.len().checked_sub(1).map(|index| self.at(index))
    }
    pub fn iter(&self) -> Iter<'_, 'link> {
        Iter { table: self, range: 0..self.len() }
    }
    pub fn iter_mut(&mut self) -> impl DoubleEndedIterator<Item = GlobalMut<'_, 'link>> + ExactSizeIterator {
        let columns = self.columns_mut();
        columns
            .defs
            .iter_mut()
            .zip(columns.values.iter_mut())
            .zip(columns.states.iter_mut())
            .zip(columns.name_starts.iter_mut())
            .zip(columns.name_lens.iter_mut())
            .map(|((((def, value), state), name_start), name_len)| GlobalMut {
                def,
                value,
                state,
                name_start,
                name_len,
            })
    }
    pub fn par_iter(&self) -> impl IndexedParallelIterator<Item = GlobalRef<'_, 'link>> {
        (0..self.len()).into_par_iter().map(|index| self.at(index))
    }
    pub fn par_iter_mut(&mut self) -> impl IndexedParallelIterator<Item = GlobalMut<'_, 'link>> {
        let columns = self.columns_mut();
        (
            columns.defs.par_iter_mut(),
            columns.values.par_iter_mut(),
            columns.states.par_iter_mut(),
            columns.name_starts.par_iter_mut(),
            columns.name_lens.par_iter_mut(),
        )
            .into_par_iter()
            .map(|(def, value, state, name_start, name_len)| GlobalMut {
                def,
                value,
                state,
                name_start,
                name_len,
            })
    }
    /// Disjoint runs of `size` globals (the last shorter), writable in parallel.
    pub fn par_chunks_mut(&mut self, size: usize) -> impl IndexedParallelIterator<Item = GlobalsMut<'_, 'link>> {
        let columns = self.columns_mut();
        (
            columns.defs.par_chunks_mut(size),
            columns.values.par_chunks_mut(size),
            columns.states.par_chunks_mut(size),
            columns.name_starts.par_chunks_mut(size),
            columns.name_lens.par_chunks_mut(size),
        )
            .into_par_iter()
            .map(|(defs, values, states, name_starts, name_lens)| GlobalsMut {
                defs,
                values,
                states,
                name_starts,
                name_lens,
            })
    }
    fn columns_mut(&mut self) -> GlobalsMut<'_, 'link> {
        GlobalsMut {
            defs: &mut self.defs,
            values: &mut self.values,
            states: &mut self.states,
            name_starts: &mut self.name_starts,
            name_lens: &mut self.name_lens,
        }
    }
    /// Room for `len` globals past the end, to be written in place by
    /// disjoint `Spare::write`s before `assume_written`.
    pub fn spare(&mut self, len: usize) -> Spare<'_, 'link> {
        self.reserve(len);
        let base = self.len();
        Spare {
            defs: self.defs.spare_capacity_mut().as_mut_ptr().cast(),
            values: self.values.spare_capacity_mut().as_mut_ptr().cast(),
            states: self.states.spare_capacity_mut().as_mut_ptr().cast(),
            name_starts: self.name_starts.spare_capacity_mut().as_mut_ptr().cast(),
            name_lens: self.name_lens.spare_capacity_mut().as_mut_ptr().cast(),
            len,
            base,
            _table: std::marker::PhantomData,
        }
    }
    /// Count the `len` globals past the end that `spare`'s writer filled.
    ///
    /// # Safety
    /// Every one of them was written through `Spare::write`.
    pub unsafe fn assume_written(&mut self, len: usize) {
        let new = self.len() + len;
        // SAFETY: the caller wrote every slot below `new` in every column.
        unsafe {
            self.defs.set_len(new);
            self.values.set_len(new);
            self.states.set_len(new);
            self.name_starts.set_len(new);
            self.name_lens.set_len(new);
        }
    }
}

/// Uninitialized room past a table's end, written in place by disjoint
/// tasks (resolution's shard walks).
pub struct Spare<'t, 'link> {
    defs: *mut Definition,
    values: *mut SymbolValue,
    states: *mut State,
    name_starts: *mut NamePtr<'link>,
    name_lens: *mut u32,
    len: usize,
    base: usize,
    _table: std::marker::PhantomData<&'t mut GlobalTable<'link>>,
}

// SAFETY: writers take disjoint indices (see `write` and `at_mut`).
unsafe impl Send for Spare<'_, '_> {}
// SAFETY: as above.
unsafe impl Sync for Spare<'_, '_> {}

impl<'link> Spare<'_, 'link> {
    pub fn len(&self) -> usize {
        self.len
    }
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }
    /// The table index slot `index` of this room becomes.
    pub fn base(&self) -> usize {
        self.base
    }
    /// Initialize slot `index` with `row`.
    ///
    /// # Safety
    /// `index < len`, and no other writer or view uses this slot now.
    #[inline]
    pub unsafe fn write(&self, index: usize, row: Global<'link>) {
        debug_assert!(index < self.len);
        // SAFETY: in the reserved room, and this caller's alone.
        unsafe {
            self.defs.add(index).write(row.def);
            self.values.add(index).write(row.value);
            self.states.add(index).write(row.state);
            self.name_starts.add(index).write(row.name.start);
            self.name_lens.add(index).write(row.name.len);
        }
    }
    /// A read-only view of an initialized slot.
    ///
    /// # Safety
    /// `index < len`, slot `index` was written, and no writable view of it lives.
    #[inline]
    pub unsafe fn at(&self, index: usize) -> GlobalRef<'_, 'link> {
        debug_assert!(index < self.len);
        // SAFETY: initialized and in the room; no writer now.
        unsafe {
            GlobalRef {
                def: &*self.defs.add(index),
                value: &*self.values.add(index),
                state: &*self.states.add(index),
                name_start: &*self.name_starts.add(index),
                name_len: &*self.name_lens.add(index),
            }
        }
    }
    /// A writable view of an initialized slot.
    ///
    /// # Safety
    /// `index < len`, slot `index` was written, and no other view of it lives.
    #[inline]
    pub unsafe fn at_mut(&self, index: usize) -> GlobalMut<'_, 'link> {
        debug_assert!(index < self.len);
        // SAFETY: initialized, in the room, and this caller's alone.
        unsafe {
            GlobalMut {
                def: &mut *self.defs.add(index),
                value: &mut *self.values.add(index),
                state: &mut *self.states.add(index),
                name_start: &mut *self.name_starts.add(index),
                name_len: &mut *self.name_lens.add(index),
            }
        }
    }
}

/// A run of globals, writable: one task's part of `par_chunks_mut`.
pub struct GlobalsMut<'a, 'link> {
    defs: &'a mut [Definition],
    values: &'a mut [SymbolValue],
    states: &'a mut [State],
    name_starts: &'a mut [NamePtr<'link>],
    name_lens: &'a mut [u32],
}

impl<'link> GlobalsMut<'_, 'link> {
    #[inline]
    pub fn len(&self) -> usize {
        self.defs.len()
    }
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.defs.is_empty()
    }
    #[inline]
    pub fn at(&self, index: usize) -> GlobalRef<'_, 'link> {
        let def = &self.defs[index];
        // SAFETY: every column has the definitions' length, checked above.
        unsafe {
            GlobalRef {
                def,
                value: self.values.get_unchecked(index),
                state: self.states.get_unchecked(index),
                name_start: self.name_starts.get_unchecked(index),
                name_len: self.name_lens.get_unchecked(index),
            }
        }
    }
    #[inline]
    pub fn get(&self, index: usize) -> Option<GlobalRef<'_, 'link>> {
        (index < self.len()).then(|| self.at(index))
    }
    #[inline]
    pub fn at_mut(&mut self, index: usize) -> GlobalMut<'_, 'link> {
        let def = &mut self.defs[index];
        // SAFETY: every column has the definitions' length, checked above.
        unsafe {
            GlobalMut {
                def,
                value: self.values.get_unchecked_mut(index),
                state: self.states.get_unchecked_mut(index),
                name_start: self.name_starts.get_unchecked_mut(index),
                name_len: self.name_lens.get_unchecked_mut(index),
            }
        }
    }
    pub fn iter(&self) -> impl Iterator<Item = GlobalRef<'_, 'link>> {
        (0..self.len()).map(|index| self.at(index))
    }
}

impl<'link> Global<'link> {
    #[inline]
    pub fn undefined(name: &'link [u8]) -> Self {
        let (start, len) = bald_global_name::NamePtr::new(name);
        Self {
            def: Definition::WeakUndef,
            value: SymbolValue::ZERO,
            state: State {
                rank: RANK_UNDEF,
                undef_type: STT_NOTYPE,
                visibility: 0,
                tls: 0,
                lost_copy: LostCopy::None,
                version_alias: false,
                variant_cc: false,
                unique: UniqueState::NONE,
                strong: 0,
            },
            name: Name { start, len },
        }
    }
    /// A read-only view of this row.
    #[inline]
    pub fn view(&self) -> GlobalRef<'_, 'link> {
        GlobalRef::of(self)
    }
    /// A writable view of this row.
    #[inline]
    pub fn view_mut(&mut self) -> GlobalMut<'_, 'link> {
        GlobalMut::of(self)
    }
    row_accessors!();
}
