//! The resolved global table and its views. The table keeps its globals in
//! three columns (definitions; state and name length; value and name start),
//! so a pass that reads definitions streams 24 bytes a global, not a whole
//! record. Consumers read and write globals only through `GlobalRef` and
//! `GlobalMut`.
use bald_elf_types::STT_NOTYPE;
use bald_elf_types::{STB_GLOBAL, STB_WEAK};
use bald_global_name::NamePtr;
use bald_global_plain::{PLAIN, PLAIN_VALUE, PLAIN_VISIBILITY, PLAIN_WEAK, Source, plain_name};
use bald_global_record::{
    Definition, LostCopy, RANK_STRONG, RANK_UNDEF, RANK_WEAK, StrongReference, TLS_COMMON, UniqueState,
    merge_visibility,
};
use bald_input_types::{FileId, SymbolValue};
use rayon::prelude::*;
use std::mem::MaybeUninit;

/// One global's binding state (12 bytes).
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

/// A global's binding state and name length, one 16-byte column.
#[derive(Clone, Copy)]
struct Core {
    state: State,
    name_len: u32,
}
const _: [(); 16] = [(); size_of::<Core>()];

/// The rest: what layout fills in, and where the name starts.
#[derive(Clone, Copy)]
struct Tail<'link> {
    value: SymbolValue,
    name_start: NamePtr<'link>,
}

/// Every resolved global, indexed by `GlobalId`, in three columns: dense
/// definitions and states for the passes that scan them, while a first
/// sight of a global writes three cache lines, not one per field.
///
/// A plain global (`Spare::write_plain`: one section definition and no
/// other state) keeps only its definition and a plain word; its state and
/// name read from them and its defining symbol, and any write but its value
/// first makes it a full record.
#[derive(Default)]
pub struct GlobalTable<'link> {
    defs: Vec<Definition>,
    cores: Vec<MaybeUninit<Core>>,
    tails: Vec<MaybeUninit<Tail<'link>>>,
    /// Per global: 0 for a full record, else its plain word (`PLAIN`).
    plain: Vec<u32>,
    /// Per input file, where plain globals' names are.
    sources: Vec<Source<'link>>,
}

/// A plain global's state.
#[inline]
fn plain_state(plain: u32) -> State {
    State {
        rank: if plain & PLAIN_WEAK != 0 { RANK_WEAK } else { RANK_STRONG },
        undef_type: STT_NOTYPE,
        visibility: ((plain >> PLAIN_VISIBILITY) & 3) as u8,
        tls: 0,
        lost_copy: LostCopy::None,
        version_alias: false,
        variant_cc: false,
        unique: UniqueState::NONE,
        strong: 0,
    }
}

/// One global, read-only. A plain global's state and name slots are not
/// initialized: they are read through `plain`.
#[derive(Clone, Copy)]
pub struct GlobalRef<'a, 'link> {
    def: &'a Definition,
    value: *const SymbolValue,
    state: *const State,
    name_start: *const NamePtr<'link>,
    name_len: *const u32,
    plain: u32,
    sources: &'a [Source<'link>],
}

/// One global, writable.
pub struct GlobalMut<'a, 'link> {
    def: &'a mut Definition,
    value: *mut SymbolValue,
    state: *mut State,
    name_start: *mut NamePtr<'link>,
    name_len: *mut u32,
    /// The plain word's slot, or null for a row outside any table.
    plain: *mut u32,
    sources: &'a [Source<'link>],
    _life: std::marker::PhantomData<&'a mut Definition>,
}

// SAFETY: the views own their slots as the references they were made from
// would (shared for `GlobalRef`, exclusive for `GlobalMut`).
unsafe impl Send for GlobalRef<'_, '_> {}
// SAFETY: as above.
unsafe impl Sync for GlobalRef<'_, '_> {}
// SAFETY: as above.
unsafe impl Send for GlobalMut<'_, '_> {}
// SAFETY: as above.
unsafe impl Sync for GlobalMut<'_, '_> {}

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
            plain: 0,
            sources: &[],
        }
    }
    /// The global's state.
    #[inline]
    fn state(&self) -> State {
        if self.plain == 0 {
            // SAFETY: a full record's state is initialized.
            unsafe { *self.state }
        } else {
            plain_state(self.plain)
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
        // SAFETY: the slot exists for 'a; MaybeUninit has its layout.
        unsafe { &*self.value.cast::<MaybeUninit<SymbolValue>>() }
    }
    /// The definition, value and rank an alias of this global takes.
    #[inline]
    pub fn resolution(&self) -> (Definition, SymbolValue, u8) {
        (*self.def, self.symbol_value(), self.state().rank)
    }
    #[inline]
    pub fn symbol_value(&self) -> SymbolValue {
        if self.plain == 0 || self.plain & PLAIN_VALUE != 0 {
            // SAFETY: a full record's, or a written plain, value.
            unsafe { *self.value }
        } else {
            SymbolValue::ZERO
        }
    }
    #[inline]
    pub fn rank(&self) -> u8 {
        self.state().rank
    }
    #[inline]
    pub fn undef_type(&self) -> u8 {
        self.state().undef_type
    }
    #[inline]
    pub fn tls(&self) -> u8 {
        self.state().tls
    }
    #[inline]
    pub fn lost_copy(&self) -> LostCopy {
        self.state().lost_copy
    }
    #[inline]
    pub fn version_alias(&self) -> bool {
        self.state().version_alias
    }
    #[inline]
    pub fn variant_cc(&self) -> bool {
        self.state().variant_cc
    }
    #[inline]
    pub fn unique(&self) -> UniqueState {
        self.state().unique
    }
    #[inline]
    pub fn visibility(&self) -> u8 {
        self.state().visibility
    }
    #[inline]
    pub fn value(&self) -> Option<u64> {
        (!matches!(self.def, Definition::DeferredUndef)).then(|| self.symbol_value().resolved_value())
    }
    #[inline]
    pub fn name(&self) -> &'link [u8] {
        if self.plain != 0 {
            return plain_name(self.def, self.plain, self.sources);
        }
        // SAFETY: a full record's pair, produced together by `NamePtr::new`.
        unsafe { (*self.name_start).get(*self.name_len) }
    }
    #[inline]
    pub fn strong_ref(&self) -> Option<StrongReference> {
        match self.state().strong {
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
            Definition::Dynamic { weak: true, .. } => self.symbol_value().resolved_value() == 0,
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
        if self.state().lost_copy == LostCopy::Unique {
            bald_elf_types::STB_GNU_UNIQUE
        } else if self.strong_ref().is_some() {
            STB_GLOBAL
        } else {
            STB_WEAK
        }
    }
    pub fn unresolved_type(&self) -> u8 {
        self.state().undef_type & 15
    }
    pub fn archive_visibility(&self) -> Option<u8> {
        let undef_type = self.state().undef_type;
        (undef_type & 0x40 != 0).then_some((undef_type >> 4) & 3)
    }
    /// LLD preserves STT_COMMON even after allocating the tentative definition.
    #[inline]
    pub fn common_type(&self, lld: bool) -> u8 {
        if self.state().tls & TLS_COMMON != 0 {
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
        match (self.state().rank, st_info >> 4) {
            (RANK_WEAK, STB_GLOBAL) => (STB_WEAK << 4) | (st_info & 0xf),
            (RANK_STRONG, STB_WEAK) => (STB_GLOBAL << 4) | (st_info & 0xf),
            _ => st_info,
        }
    }
    /// A copy of the global as a row.
    #[inline]
    pub fn to_record(&self) -> Global<'link> {
        let (start, len) = NamePtr::new(self.name());
        Global { def: *self.def, value: self.symbol_value(), state: self.state(), name: Name { start, len } }
    }
}

impl<'a, 'link> GlobalMut<'a, 'link> {
    bald_global_accessors::getters_via!(as_ref);
    /// A writable view of a row outside any table.
    #[inline]
    pub fn of(row: &'a mut Global<'link>) -> Self {
        Self {
            def: &mut row.def,
            value: &mut row.value,
            state: &mut row.state,
            name_start: &mut row.name.start,
            name_len: &mut row.name.len,
            plain: std::ptr::null_mut(),
            sources: &[],
            _life: std::marker::PhantomData,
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
            plain: self.plain_word(),
            sources: self.sources,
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
            plain: self.plain,
            sources: self.sources,
            _life: std::marker::PhantomData,
        }
    }
    /// The plain word, 0 for a full record.
    #[inline]
    fn plain_word(&self) -> u32 {
        // SAFETY: a non-null slot is this view's.
        if self.plain.is_null() { 0 } else { unsafe { *self.plain } }
    }
    #[inline]
    pub fn def_for_prefetch(&self) -> &impl Sized {
        &*self.def
    }
    #[inline]
    pub fn value_for_prefetch(&self) -> &impl Sized {
        // SAFETY: the slot exists while this view does; MaybeUninit has its layout.
        unsafe { &*self.value.cast::<MaybeUninit<SymbolValue>>() }
    }
    /// The global's state, writable: a plain global becomes a full record.
    #[inline]
    fn state_mut(&mut self) -> &mut State {
        self.promote();
        // SAFETY: a full record's state is initialized, and this view's alone.
        unsafe { &mut *self.state }
    }
    /// Make a plain global a full record (its state, name and value written).
    #[inline]
    fn promote(&mut self) {
        let plain = self.plain_word();
        if plain == 0 {
            return;
        }
        let (start, len) = NamePtr::new(plain_name(self.def, plain, self.sources));
        // SAFETY: this view's slots, written whole.
        unsafe {
            self.state.write(plain_state(plain));
            self.name_start.write(start);
            self.name_len.write(len);
            if plain & PLAIN_VALUE == 0 {
                self.value.write(SymbolValue::ZERO);
            }
            *self.plain = 0;
        }
    }
    #[inline]
    pub fn set_def(&mut self, def: Definition) {
        self.promote();
        *self.def = def;
    }
    /// Take another global's definition, value and rank (an alias's binding).
    #[inline]
    pub fn set_resolution(&mut self, def: Definition, value: SymbolValue, rank: u8) {
        self.state_mut().rank = rank;
        *self.def = def;
        // SAFETY: a full record's slot, this view's alone.
        unsafe { self.value.write(value) };
    }
    #[inline]
    pub fn set_symbol_value(&mut self, value: SymbolValue) {
        // SAFETY: this view's slot.
        unsafe { self.value.write(value) };
        if self.plain_word() != 0 {
            // SAFETY: nonzero, so a table's slot, this view's alone.
            unsafe { *self.plain |= PLAIN_VALUE };
        }
    }
    #[inline]
    pub fn set_rank(&mut self, rank: u8) {
        self.state_mut().rank = rank;
    }
    #[inline]
    pub fn set_undef_type(&mut self, undef_type: u8) {
        self.state_mut().undef_type = undef_type;
    }
    #[inline]
    pub fn set_visibility(&mut self, visibility: u8) {
        self.state_mut().visibility = visibility;
    }
    #[inline]
    pub fn set_tls(&mut self, tls: u8) {
        self.state_mut().tls = tls;
    }
    #[inline]
    pub fn set_lost_copy(&mut self, lost_copy: LostCopy) {
        self.state_mut().lost_copy = lost_copy;
    }
    #[inline]
    pub fn set_version_alias(&mut self, version_alias: bool) {
        self.state_mut().version_alias = version_alias;
    }
    #[inline]
    pub fn set_variant_cc(&mut self, variant_cc: bool) {
        self.state_mut().variant_cc = variant_cc;
    }
    #[inline]
    pub fn set_unique(&mut self, unique: UniqueState) {
        self.state_mut().unique = unique;
    }
    #[inline]
    pub fn set_name(&mut self, name: &'link [u8]) {
        self.promote();
        let (start, len) = bald_global_name::NamePtr::new(name);
        // SAFETY: a full record's slots, this view's alone.
        unsafe {
            self.name_start.write(start);
            self.name_len.write(len);
        }
    }
    #[inline]
    pub fn set_strong_ref(&mut self, reference: Option<StrongReference>) {
        self.state_mut().strong = match reference {
            None => 0,
            Some(StrongReference::Forced) => 1,
            Some(StrongReference::Expression) => 2,
            Some(StrongReference::File(file)) => file.get().checked_add(3).expect("input file index overflow"),
        };
    }
    pub fn set_unresolved_type(&mut self, kind: u8) {
        let state = self.state_mut();
        state.undef_type = (state.undef_type & 0xf0) | (kind & 15);
    }
    /// LLD excludes archives by locality, without changing published visibility.
    pub fn hide_archive(&mut self) {
        let state = self.state_mut();
        if state.undef_type & 0x40 == 0 {
            state.undef_type |= 0x40 | ((state.visibility & 3) << 4);
        }
        state.visibility = merge_visibility(state.visibility, 2);
    }
    /// Replace the whole global.
    #[inline]
    pub fn set_record(&mut self, row: Global<'link>) {
        *self.def = row.def;
        // SAFETY: this view's slots, written whole.
        unsafe {
            self.value.write(row.value);
            self.state.write(row.state);
            self.name_start.write(row.name.start);
            self.name_len.write(row.name.len);
            if !self.plain.is_null() {
                *self.plain = 0;
            }
        }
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
        if capacity < 1 << 16 {
            return Self {
                defs: Vec::with_capacity(capacity),
                cores: Vec::with_capacity(capacity),
                tails: Vec::with_capacity(capacity),
                plain: Vec::with_capacity(capacity),
                sources: Vec::new(),
            };
        }
        // A fresh large column costs a page fault on its allocating thread
        // (the allocator writes into it): take the columns' in parallel.
        let (((defs, cores), tails), plain) = rayon::join(
            || {
                rayon::join(
                    || rayon::join(|| Vec::with_capacity(capacity), || Vec::with_capacity(capacity)),
                    || Vec::with_capacity(capacity),
                )
            },
            || Vec::with_capacity(capacity),
        );
        Self { defs, cores, tails, plain, sources: Vec::new() }
    }
    /// Where plain globals' names are: each input file's symbols and string
    /// table, by `FileId`.
    pub fn set_sources(&mut self, sources: Vec<Source<'link>>) {
        self.sources = sources;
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
        self.cores.reserve(additional);
        self.tails.reserve(additional);
        self.plain.reserve(additional);
    }
    pub fn push(&mut self, row: Global<'link>) {
        let (def, core, tail) = split(row);
        self.defs.push(def);
        self.cores.push(MaybeUninit::new(core));
        self.tails.push(MaybeUninit::new(tail));
        self.plain.push(0);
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
            cores: fresh(self.cores),
            tails: fresh(self.tails),
            plain: fresh(self.plain),
            sources: self.sources,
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
        self.cores.truncate(len);
        self.tails.truncate(len);
        self.plain.truncate(len);
    }
    /// Global `index`; panics past the end.
    #[inline]
    pub fn at(&self, index: usize) -> GlobalRef<'_, 'link> {
        let def = &self.defs[index];
        // SAFETY: every column has the definitions' length, checked above.
        unsafe {
            let (core, tail) = (self.cores.get_unchecked(index), self.tails.get_unchecked(index));
            view(def, core, tail, *self.plain.get_unchecked(index), &self.sources)
        }
    }
    /// Global `index`, writable; panics past the end.
    #[inline]
    pub fn at_mut(&mut self, index: usize) -> GlobalMut<'_, 'link> {
        let def = &mut self.defs[index];
        // SAFETY: every column has the definitions' length, checked above.
        unsafe {
            let (core, tail) = (self.cores.get_unchecked_mut(index), self.tails.get_unchecked_mut(index));
            view_mut(def, core, tail, self.plain.get_unchecked_mut(index), &self.sources)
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
        let sources = &self.sources;
        let tails = self.cores.iter_mut().zip(self.tails.iter_mut()).zip(self.plain.iter_mut());
        self.defs
            .iter_mut()
            .zip(tails)
            .map(move |(def, ((core, tail), plain))| view_mut(def, core, tail, plain, sources))
    }
    pub fn par_iter(&self) -> impl IndexedParallelIterator<Item = GlobalRef<'_, 'link>> {
        (0..self.len()).into_par_iter().map(|index| self.at(index))
    }
    pub fn par_iter_mut(&mut self) -> impl IndexedParallelIterator<Item = GlobalMut<'_, 'link>> {
        let sources = &self.sources;
        (self.defs.par_iter_mut(), self.cores.par_iter_mut(), self.tails.par_iter_mut(), self.plain.par_iter_mut())
            .into_par_iter()
            .map(move |(def, core, tail, plain)| view_mut(def, core, tail, plain, sources))
    }
    /// Disjoint runs of `size` globals (the last shorter), writable in parallel.
    pub fn par_chunks_mut(&mut self, size: usize) -> impl IndexedParallelIterator<Item = GlobalsMut<'_, 'link>> {
        let sources = &self.sources;
        (
            self.defs.par_chunks_mut(size),
            self.cores.par_chunks_mut(size),
            self.tails.par_chunks_mut(size),
            self.plain.par_chunks_mut(size),
        )
            .into_par_iter()
            .map(move |(defs, cores, tails, plain)| GlobalsMut { defs, cores, tails, plain, sources })
    }
    /// Room for `len` globals past the end, to be written in place by
    /// disjoint `Spare::write`s before `assume_written`.
    pub fn spare(&mut self, len: usize) -> Spare<'_, 'link> {
        self.reserve(len);
        let base = self.len();
        Spare {
            defs: self.defs.spare_capacity_mut().as_mut_ptr().cast(),
            cores: self.cores.spare_capacity_mut().as_mut_ptr().cast(),
            tails: self.tails.spare_capacity_mut().as_mut_ptr().cast(),
            plain: self.plain.spare_capacity_mut().as_mut_ptr().cast(),
            sources: &self.sources,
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
        // SAFETY: the caller wrote every slot below `new` in both columns.
        unsafe {
            self.defs.set_len(new);
            self.cores.set_len(new);
            self.tails.set_len(new);
            self.plain.set_len(new);
        }
    }
}

#[inline(always)]
fn split(row: Global<'_>) -> (Definition, Core, Tail<'_>) {
    (row.def, Core { state: row.state, name_len: row.name.len }, Tail { value: row.value, name_start: row.name.start })
}
#[inline(always)]
fn view<'a, 'link>(
    def: &'a Definition,
    core: &'a MaybeUninit<Core>,
    tail: &'a MaybeUninit<Tail<'link>>,
    plain: u32,
    sources: &'a [Source<'link>],
) -> GlobalRef<'a, 'link> {
    let (core, tail) = (core.as_ptr(), tail.as_ptr());
    // SAFETY: field projections of live slots; nothing is read here.
    unsafe {
        GlobalRef {
            def,
            value: &raw const (*tail).value,
            state: &raw const (*core).state,
            name_start: &raw const (*tail).name_start,
            name_len: &raw const (*core).name_len,
            plain,
            sources,
        }
    }
}
#[inline(always)]
fn view_mut<'a, 'link>(
    def: &'a mut Definition,
    core: &'a mut MaybeUninit<Core>,
    tail: &'a mut MaybeUninit<Tail<'link>>,
    plain: &'a mut u32,
    sources: &'a [Source<'link>],
) -> GlobalMut<'a, 'link> {
    let (core, tail) = (core.as_mut_ptr(), tail.as_mut_ptr());
    // SAFETY: field projections of live slots; nothing is read here.
    unsafe {
        GlobalMut {
            def,
            value: &raw mut (*tail).value,
            state: &raw mut (*core).state,
            name_start: &raw mut (*tail).name_start,
            name_len: &raw mut (*core).name_len,
            plain,
            sources,
            _life: std::marker::PhantomData,
        }
    }
}

/// Uninitialized room past a table's end, written in place by disjoint
/// tasks (resolution's shard walks).
pub struct Spare<'t, 'link> {
    defs: *mut Definition,
    cores: *mut MaybeUninit<Core>,
    tails: *mut MaybeUninit<Tail<'link>>,
    plain: *mut u32,
    sources: &'t [Source<'link>],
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
        let (def, core, tail) = split(row);
        // SAFETY: in the reserved room, and this caller's alone.
        unsafe {
            self.defs.add(index).write(def);
            self.cores.add(index).write(MaybeUninit::new(core));
            self.tails.add(index).write(MaybeUninit::new(tail));
            self.plain.add(index).write(0);
        }
    }
    /// Initialize slot `index` as a plain global: `def` (a section's) with
    /// the plain word `word` (`plain_word`), its name its symbol's.
    ///
    /// # Safety
    /// As `write`; `def` is `Definition::Section` of an input the table's
    /// sources cover, whose symbol's name is `word`'s length long.
    #[inline]
    pub unsafe fn write_plain(&self, index: usize, def: Definition, word: u32) {
        debug_assert!(index < self.len && word & PLAIN != 0 && matches!(def, Definition::Section(_)));
        // SAFETY: in the reserved room, and this caller's alone.
        unsafe {
            self.defs.add(index).write(def);
            self.plain.add(index).write(word);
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
            view(
                &*self.defs.add(index),
                &*self.cores.add(index),
                &*self.tails.add(index),
                *self.plain.add(index),
                self.sources,
            )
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
            let (core, tail) = (&mut *self.cores.add(index), &mut *self.tails.add(index));
            view_mut(&mut *self.defs.add(index), core, tail, &mut *self.plain.add(index), self.sources)
        }
    }
}

/// A run of globals, writable: one task's part of `par_chunks_mut`.
pub struct GlobalsMut<'a, 'link> {
    defs: &'a mut [Definition],
    cores: &'a mut [MaybeUninit<Core>],
    tails: &'a mut [MaybeUninit<Tail<'link>>],
    plain: &'a mut [u32],
    sources: &'a [Source<'link>],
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
            let (core, tail) = (self.cores.get_unchecked(index), self.tails.get_unchecked(index));
            view(def, core, tail, *self.plain.get_unchecked(index), self.sources)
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
            let (core, tail) = (self.cores.get_unchecked_mut(index), self.tails.get_unchecked_mut(index));
            view_mut(def, core, tail, self.plain.get_unchecked_mut(index), self.sources)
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
    bald_global_accessors::row_accessors!();
}
