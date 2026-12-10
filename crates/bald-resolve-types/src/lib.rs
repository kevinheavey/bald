//! Sharded global symbol resolution in deterministic input order.
//! Per-file dense maps let relocations reference globals without hashing names.
use bald_elf_types::{STB_GLOBAL, STB_WEAK, STT_NOTYPE};
use bald_global_name::NamePtr;
use bald_input_name::NameHashKeys;
use bald_input_types::{DsoId, FileId, GlobalId, InputSymbolId, SymbolValue};
use bald_resolve_side::{
    CrossRefOwners, DebugUnwrap, GcParents, GlobalValues, LostCopy, PositionalHistory, ProvideActivation, ScriptSymbol,
    UniqueState, merge_visibility, start_stop_section_name,
};
use rayon::prelude::{IndexedParallelIterator, IntoParallelRefIterator, IntoParallelRefMutIterator, ParallelIterator};
use rustc_hash::FxHashMap;
use std::mem::MaybeUninit;
pub const NSHARDS: usize = bald_input_types::NAME_SHARDS;
pub type ShardEntry = bald_resolve_names::ShardEntry;
pub type Shard = bald_resolve_names::Shard;
pub type NameIndex<'link> = bald_resolve_names::NameIndex<'link>;

#[inline]
pub fn name_confirm(keys: &NameHashKeys, name: &[u8]) -> u64 {
    bald_input_name::name_confirm(keys, name)
}

/// The equality decision used by every name table after routing: keyed identity hash and length must agree.
#[inline]
pub fn same_name(ec: u64, elen: usize, c: u64, len: usize) -> bool {
    ec == c && elen == len
}

/// Deterministic route sample of a symbol name, for the few by-name entries (lookup, --defsym, linker-defined names); real symbols get it from parse-time metadata.
#[inline]
pub fn name_hash(name: &[u8]) -> u64 {
    bald_input_name::name_bytes_hash(name)
}

#[inline]
pub fn shard_of_hash(h: u64) -> usize {
    (h as usize) & (NSHARDS - 1)
}

#[derive(Clone, Copy, Debug, Hash)]
pub enum Definition {
    /// Defined relative to a section (or SHN_ABS) in an input file.
    Section(InputSymbolId),
    /// Tentative definition; allocated in .bss during layout.
    Common { size: u64, align: u64 },
    /// Provided by the linker itself (e.g. __bss_start); value set after layout.
    LinkerDefined,
    /// An absolute value with ELF metadata, from --defsym or --just-symbols.
    Absolute {
        value: u64,
        size: u64,
        sym_type: u8,
        /// A GNU version-node symbol: exported at the base version.
        version_name: bool,
    },
    /// Weakly referenced but never defined; resolves to address 0.
    WeakUndef,
    /// Strongly referenced but undefined, where we expect every reference to
    /// be consumed by relocation relaxation (__tls_get_addr, or s390x's
    /// __tls_get_offset, when all GD/LD TLS sequences relax). Any surviving
    /// reference is an error at relocation time.
    DeferredUndef,
    /// Defined by a shared object; bound at runtime. The link-time value is
    /// the canonical PLT entry (functions) or the .bss copy (data with
    /// direct references), assigned during layout. A source without a DSO is
    /// a symbol left undefined in a shared library (resolved at load from
    /// wherever): an import with no provider, no version, never copied.
    Dynamic {
        source: DynamicSource,
        sym_type: u8,
        size: u64,
        /// The symbol was only ever weakly referenced: its .dynsym entry is
        /// STB_WEAK, so the loader binds it to 0 rather than erroring when no
        /// definition is found (e.g. crtbeginS's `__gmon_start__`).
        weak: bool,
    },
    /// Allocated COMMON claimed by `/DISCARD/`; live references are errors.
    DiscardedCommon { size: u64 },
}

impl Definition {
    #[inline]
    pub const fn section(&self) -> Option<InputSymbolId> {
        match *self {
            Self::Section(symbol) => Some(symbol),
            Self::Common { .. }
            | Self::LinkerDefined
            | Self::Absolute { .. }
            | Self::WeakUndef
            | Self::DeferredUndef
            | Self::Dynamic { .. }
            | Self::DiscardedCommon { .. } => None,
        }
    }
    /// The ELF type a shared-library definition was imported with.
    #[inline]
    pub const fn dynamic_type(&self) -> Option<u8> {
        match *self {
            Self::Dynamic { sym_type, .. } => Some(sym_type),
            Self::Section(_)
            | Self::Common { .. }
            | Self::LinkerDefined
            | Self::Absolute { .. }
            | Self::WeakUndef
            | Self::DeferredUndef
            | Self::DiscardedCommon { .. } => None,
        }
    }
}

// Resolution stores one definition per global symbol, so keep the typed
// dynamic-provider state from growing this hot table.
const _: [(); 24] = [(); std::mem::size_of::<Definition>()];

/// Compact provider state for a dynamic definition. Zero means an unresolved shared-library import; actual DSO IDs are encoded as `id + 1`, keeping the field four bytes without exposing a fake `DsoId`.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DynamicSource(u32);

impl DynamicSource {
    pub const UNRESOLVED: Self = Self(0);

    #[inline]
    pub fn provider(dso: DsoId) -> Self {
        // ELF finish validates the finalized DSO count before resolution, so
        // every zero-based provider ID leaves zero available for UNRESOLVED.
        debug_assert!(dso.get() < u32::MAX);
        Self(dso.get() + 1)
    }

    #[inline]
    pub const fn dso(self) -> Option<DsoId> {
        if self.0 == 0 { None } else { Some(DsoId::from_u32(self.0 - 1)) }
    }
}

const _: [(); 4] = [(); std::mem::size_of::<DynamicSource>()];
/// A global's fields besides its definition and name start: one 16-byte
/// element of `GlobalTable`'s state column.
#[derive(Clone, Copy)]
#[repr(C)]
pub struct GlobalState {
    name_len: u32,
    /// Origin of a non-weak undefined reference, if one was seen, as
    /// `strong_ref()` encodes it: 0 none, 1 forced, 2 expression, else file + 3.
    strong: u32,
    rank: u8,
    /// Low nibble: ELF type. Bits 4–6: archive visibility; bit 7: settled IR COMMON provider.
    undef_type: u8,
    /// Merged ELF visibility; non-default undefined symbols cannot bind dynamically.
    visibility: u8,
    /// `TLS_*` reference/definition bits used to refuse mismatched addressing models.
    tls: u8,
    /// Definition discarded with COMDAT; weak losses affect only their own references.
    lost_copy: LostCopy,
    /// Redundant spelling folded into a canonical version.
    version_alias: bool,
    /// AArch64 variant PCS / RISC-V variant calling convention.
    variant_cc: bool,
    /// LLD UNIQUE winner or losing-definition history.
    unique: UniqueState,
}
const _: [(); 16] = [(); std::mem::size_of::<GlobalState>()];

/// One global as a standalone value: the parts a `GlobalTable` stores in its columns.
#[derive(Clone, Copy)]
pub struct Global<'link> {
    name: NamePtr<'link>,
    state: GlobalState,
    def: Definition,
}

pub const TLS_REFERENCE: u8 = 1;
/// A non-TLS reference or a definition competing with TLS was seen.
pub const TLS_PLAIN_REFERENCE: u8 = 2;
/// A tentative TLS definition (STT_TLS with SHN_COMMON).
pub const TLS_COMMON: u8 = 4;
/// Sparse original LTO COMMON binding, using the spare unresolved-type bit.
pub const IR_COMMON_PROVIDER: u8 = 0x80;

/// Whether a definition of the given TLS-ness conflicts with the references recorded in `tls`.
#[inline]
pub const fn tls_mismatch(tls: u8, definition_is_tls: bool) -> bool {
    if definition_is_tls { tls & TLS_PLAIN_REFERENCE != 0 } else { tls & TLS_REFERENCE != 0 }
}

// Definition-history and TLS state must not enlarge this hot table.
const _: [(); 48] = [(); std::mem::size_of::<Global<'static>>()];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StrongReference {
    File(FileId),
    Forced,
    /// An LLD expression operand is a regular use, independent of object binding.
    Expression,
}

// Replacing the sentinel-bearing Option<u32> must not enlarge the hot Global
// record: the explicit state is representationally free.
const _: [(); std::mem::size_of::<Option<u32>>()] = [(); std::mem::size_of::<Option<StrongReference>>()];

/// The getters of `Global`, `GlobalView` and `GlobalMut`, written once over
/// each type's `def_ref`, `state_ref` and `name_ref`.
macro_rules! getters {
    () => {
        parts! { ref def_ref def: Definition, state_ref state: GlobalState, name_ref name: NamePtr<'link> }
        /// The address `value` (its entry in `GlobalValues`) gives this global,
        /// unless every reference must have relaxed away.
        #[inline]
        pub fn value(&self, value: SymbolValue) -> Option<u64> {
            (!matches!(self.def_ref(), Definition::DeferredUndef)).then(|| value.resolved_value())
        }
        #[inline]
        pub fn name(&self) -> &'link [u8] {
            // SAFETY: the pair was produced together by `NamePtr::new`.
            unsafe { self.name_ref().get(self.state_ref().name_len) }
        }
        #[inline]
        pub fn strong_ref(&self) -> Option<StrongReference> {
            match self.state_ref().strong {
                0 => None,
                1 => Some(StrongReference::Forced),
                2 => Some(StrongReference::Expression),
                file => Some(StrongReference::File(FileId::from_u32(file - 3))),
            }
        }
        /// `value` is this global's entry in `GlobalValues`.
        #[inline]
        pub fn is_undefined_weak(&self, value: SymbolValue) -> bool {
            match self.def_ref() {
                Definition::WeakUndef => true,
                Definition::Dynamic { weak: true, .. } => value.resolved_value() == 0,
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
        pub fn is_unbound_weak(&self, value: SymbolValue) -> bool {
            self.strong_ref().is_none() && self.is_undefined_weak(value)
        }
        /// Earliest strong input or forced reference, for positional DSO selection.
        #[inline]
        pub fn strong_reference(&self) -> Option<StrongReference> {
            self.strong_ref()
        }
        /// Binding preserved for a definition lost during COMDAT selection.
        #[inline]
        pub fn unresolved_binding(&self) -> u8 {
            if self.lost_copy() == LostCopy::Unique {
                bald_elf_types::STB_GNU_UNIQUE
            } else if self.strong_ref().is_some() {
                bald_elf_types::STB_GLOBAL
            } else {
                bald_elf_types::STB_WEAK
            }
        }
        #[inline]
        pub fn unresolved_type(&self) -> u8 {
            self.undef_type() & 15
        }
        #[inline]
        pub fn archive_visibility(&self) -> Option<u8> {
            (self.undef_type() & 0x40 != 0).then_some((self.undef_type() >> 4) & 3)
        }
        /// LLD preserves STT_COMMON even after allocating the tentative definition.
        #[inline]
        pub fn common_type(&self, lld: bool) -> u8 {
            if self.tls() & TLS_COMMON != 0 {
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
        #[inline]
        pub fn defined_info(&self, st_info: u8) -> u8 {
            match (self.rank(), st_info >> 4) {
                (RANK_WEAK, STB_GLOBAL) => (STB_WEAK << 4) | (st_info & 0xf),
                (RANK_STRONG, STB_WEAK) => (STB_GLOBAL << 4) | (st_info & 0xf),
                _ => st_info,
            }
        }
        #[inline]
        pub fn def(&self) -> Definition {
            *self.def_ref()
        }
        #[inline]
        pub fn to_global(&self) -> Global<'link> {
            Global { name: *self.name_ref(), state: *self.state_ref(), def: *self.def_ref() }
        }
        state_fields! { get: rank: u8, undef_type: u8, visibility: u8, tls: u8, lost_copy: LostCopy,
        version_alias: bool, variant_cc: bool, unique: UniqueState }
    };
}

/// The setters of `Global` and `GlobalMut`, over `def_mut`, `state_mut` and `name_mut`.
macro_rules! setters {
    () => {
        parts! { mut def_mut def: Definition, state_mut state: GlobalState, name_mut name: NamePtr<'link> }
        #[inline]
        pub fn set_name(&mut self, name: &'link [u8]) {
            (*self.name_mut(), self.state_mut().name_len) = NamePtr::new(name);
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
        #[inline]
        pub fn set_unresolved_type(&mut self, kind: u8) {
            let state = self.state_mut();
            state.undef_type = (state.undef_type & 0xf0) | (kind & 15);
        }
        /// LLD excludes archives by locality, without changing published visibility.
        #[inline]
        pub fn hide_archive(&mut self) {
            let state = self.state_mut();
            if state.undef_type & 0x40 == 0 {
                state.undef_type |= 0x40 | ((state.visibility & 3) << 4);
            }
            state.visibility = merge_visibility(state.visibility, 2);
        }
        #[inline]
        pub fn set_def(&mut self, value: Definition) {
            *self.def_mut() = value;
        }
        #[inline]
        pub fn or_tls(&mut self, bits: u8) {
            self.state_mut().tls |= bits;
        }
        state_fields! { set: set_rank rank: u8, set_undef_type undef_type: u8, set_visibility visibility: u8,
        set_tls tls: u8, set_lost_copy lost_copy: LostCopy, set_version_alias version_alias: bool,
        set_variant_cc variant_cc: bool, set_unique unique: UniqueState }
    };
}

/// A record's parts, by `&` or `&mut` (deref coercion makes one body serve fields that are values or references).
macro_rules! parts {
    (ref $($f:ident $field:ident: $ty:ty),*) => {$( #[inline] fn $f(&self) -> &$ty { &self.$field } )*};
    (mut $($f:ident $field:ident: $ty:ty),*) => {$( #[inline] fn $f(&mut self) -> &mut $ty { &mut self.$field } )*};
}
/// By-value getters or setters of `GlobalState`'s plain fields.
macro_rules! state_fields {
    (get: $($field:ident: $ty:ty),*) => {$(
        #[inline] pub fn $field(&self) -> $ty { self.state_ref().$field }
    )*};
    (set: $($set:ident $field:ident: $ty:ty),*) => {$(
        #[inline] pub fn $set(&mut self, value: $ty) { self.state_mut().$field = value; }
    )*};
}

impl<'link> Global<'link> {
    getters!();
    setters!();
    #[inline]
    pub fn undefined(name: &'link [u8]) -> Self {
        let (name, name_len) = NamePtr::new(name);
        let state = GlobalState {
            name_len,
            strong: 0,
            rank: RANK_UNDEF,
            undef_type: STT_NOTYPE,
            visibility: 0,
            tls: 0,
            lost_copy: LostCopy::None,
            version_alias: false,
            variant_cc: false,
            unique: UniqueState::NONE,
        };
        Self { name, state, def: Definition::WeakUndef }
    }
}

pub const RANK_UNDEF: u8 = 0;
pub const RANK_WEAK: u8 = 1;
pub const RANK_COMMON: u8 = 2;
pub const RANK_STRONG: u8 = 3;

/// Original binding and visibility of a symbol assigned in a rejected body.
#[derive(Clone, Copy, Default)]
pub struct RejectedSymbol {
    pub original: Option<Definition>,
    pub hidden: bool,
    pub original_rank: u8,
    pub original_visibility: u8,
}
const _: [(); 32] = [(); std::mem::size_of::<RejectedSymbol>()];

/// Zero or one boxed table, carried in a Vec to preserve the resolution record width. Ordinary links allocate nothing; populated scripts retain constant-time lookup.
#[derive(Default)]
pub struct RejectedSymbols(Vec<FxHashMap<GlobalId, RejectedSymbol>>);
const _: [(); std::mem::size_of::<FxHashMap<GlobalId, RejectedSymbol>>()] =
    [(); std::mem::size_of::<RejectedSymbols>() + std::mem::size_of::<Option<Box<FxHashMap<GlobalId, u32>>>>()];

impl std::ops::Deref for RejectedSymbols {
    type Target = FxHashMap<GlobalId, RejectedSymbol>;
    fn deref(&self) -> &Self::Target {
        static EMPTY: FxHashMap<GlobalId, RejectedSymbol> = FxHashMap::with_hasher(rustc_hash::FxBuildHasher);
        self.0.first().unwrap_or(&EMPTY)
    }
}

impl RejectedSymbols {
    pub fn is_empty(&self) -> bool {
        self.0.first().is_none_or(|map| map.is_empty())
    }
    pub fn get(&self, id: &GlobalId) -> Option<&RejectedSymbol> {
        self.0.first().and_then(|map| map.get(id))
    }
    pub fn insert(&mut self, id: GlobalId, symbol: RejectedSymbol) {
        if self.0.is_empty() {
            self.0 = vec![FxHashMap::default()];
        }
        self.0[0].insert(id, symbol);
    }
}

/// Every global of a link, indexed by `GlobalId`, in three columns: passes
/// that read definitions or state touch only those, and the walk's first
/// write of a global touches one line of each dense column. The columns'
/// lengths are always equal.
#[derive(Default)]
pub struct GlobalTable<'link> {
    defs: Vec<Definition>,
    state: Vec<GlobalState>,
    names: Vec<NamePtr<'link>>,
}
/// One global, read-only.
#[derive(Clone, Copy)]
pub struct GlobalView<'a, 'link> {
    def: &'a Definition,
    state: &'a GlobalState,
    name: &'a NamePtr<'link>,
}
/// One global, writable: a table's element, or a standalone `Global` (`of`).
pub struct GlobalMut<'a, 'link> {
    def: &'a mut Definition,
    state: &'a mut GlobalState,
    name: &'a mut NamePtr<'link>,
}
/// A run of consecutive globals for one writer (`GlobalTable::par_chunks_mut`); its columns' lengths are equal.
pub struct GlobalChunkMut<'a, 'link> {
    defs: &'a mut [Definition],
    state: &'a mut [GlobalState],
    names: &'a mut [NamePtr<'link>],
}
/// Uninitialized room for consecutive globals past a table's end
/// (`GlobalTable::spare_mut`), written in place; its columns' lengths are equal.
pub struct GlobalSpare<'a, 'link> {
    defs: &'a mut [MaybeUninit<Definition>],
    state: &'a mut [MaybeUninit<GlobalState>],
    names: &'a mut [MaybeUninit<NamePtr<'link>>],
}

/// The parts of the record at `$i` of three equal-length columns, checked once against their length.
macro_rules! element {
    ($ty:ident, $cols:expr, $i:expr, $get:ident) => {{
        let (index, (defs, state, names)) = ($i, $cols);
        assert!(index < defs.len(), "global index out of range");
        // SAFETY: in bounds of every column, as their lengths are equal.
        unsafe { $ty { def: defs.$get(index), state: state.$get(index), name: names.$get(index) } }
    }};
}

impl<'link> GlobalView<'_, 'link> {
    getters!();
    /// A hint to fetch this global's definition, for walks that read it a few steps later.
    #[inline(always)]
    pub fn prefetch(self) {
        bald_parallel_write::prefetch_read(self.def);
    }
}

impl<'a, 'link> GlobalMut<'a, 'link> {
    getters!();
    setters!();
    /// A standalone record, written through the same accessors as a table's.
    #[inline]
    pub fn of(global: &'a mut Global<'link>) -> Self {
        Self { def: &mut global.def, state: &mut global.state, name: &mut global.name }
    }
    /// Replace the whole record.
    #[inline]
    pub fn set(&mut self, global: Global<'link>) {
        (*self.def, *self.state, *self.name) = (global.def, global.state, global.name);
    }
    /// A shorter-lived handle on the same global, for a callee that takes one by value.
    #[inline]
    pub fn reborrow(&mut self) -> GlobalMut<'_, 'link> {
        GlobalMut { def: self.def, state: self.state, name: self.name }
    }
    #[inline]
    pub fn view(&self) -> GlobalView<'_, 'link> {
        GlobalView { def: self.def, state: self.state, name: self.name }
    }
}

impl<'a, 'link> GlobalChunkMut<'a, 'link> {
    #[inline]
    pub fn len(&self) -> usize {
        self.defs.len()
    }
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.defs.is_empty()
    }
    /// The chunk's `index`th global.
    #[inline]
    pub fn at(&self, index: usize) -> GlobalView<'_, 'link> {
        element!(GlobalView, (&*self.defs, &*self.state, &*self.names), index, get_unchecked)
    }
    /// The chunk's `index`th global, writable.
    #[inline]
    pub fn at_mut(&mut self, index: usize) -> GlobalMut<'_, 'link> {
        element!(GlobalMut, (&mut *self.defs, &mut *self.state, &mut *self.names), index, get_unchecked_mut)
    }
    /// The chunk's `index`th global, or `None` past its end.
    #[inline]
    pub fn try_at(&self, index: usize) -> Option<GlobalView<'_, 'link>> {
        (index < self.len()).then(|| self.at(index))
    }
    #[inline]
    pub fn iter(&self) -> impl ExactSizeIterator<Item = GlobalView<'_, 'link>> {
        let columns = self.defs.iter().zip(&*self.state).zip(&*self.names);
        columns.map(|((def, state), name)| GlobalView { def, state, name })
    }
    /// The first `mid` globals, and the rest.
    #[inline]
    pub fn split_at_mut(self, mid: usize) -> (Self, Self) {
        let (defs, defs_tail) = self.defs.split_at_mut(mid);
        let (state, state_tail) = self.state.split_at_mut(mid);
        let (names, names_tail) = self.names.split_at_mut(mid);
        (Self { defs, state, names }, Self { defs: defs_tail, state: state_tail, names: names_tail })
    }
    /// The first global, writable for the chunk's lifetime, and the rest.
    #[inline]
    pub fn split_first_mut(self) -> Option<(GlobalMut<'a, 'link>, Self)> {
        if self.is_empty() {
            return None;
        }
        let (first, rest) = self.split_at_mut(1);
        let global = GlobalMut { def: &mut first.defs[0], state: &mut first.state[0], name: &mut first.names[0] };
        Some((global, rest))
    }
}

impl<'a, 'link> GlobalSpare<'a, 'link> {
    #[inline]
    pub fn len(&self) -> usize {
        self.defs.len()
    }
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.defs.is_empty()
    }
    /// The first `mid` slots, and the rest.
    #[inline]
    pub fn split_at_mut(self, mid: usize) -> (Self, Self) {
        let (defs, defs_tail) = self.defs.split_at_mut(mid);
        let (state, state_tail) = self.state.split_at_mut(mid);
        let (names, names_tail) = self.names.split_at_mut(mid);
        (Self { defs, state, names }, Self { defs: defs_tail, state: state_tail, names: names_tail })
    }
    /// Initialize the `index`th slot with `global`.
    #[inline]
    pub fn write(&mut self, index: usize, global: Global<'link>) {
        let slot = element!(SpareSlot, (&mut *self.defs, &mut *self.state, &mut *self.names), index, get_unchecked_mut);
        slot.def.write(global.def);
        slot.state.write(global.state);
        slot.name.write(global.name);
    }
    /// The `index`th global, writable.
    /// # Safety
    /// `write` initialized the slot.
    #[inline]
    pub unsafe fn assume_init_mut(&mut self, index: usize) -> GlobalMut<'_, 'link> {
        let slot = element!(SpareSlot, (&mut *self.defs, &mut *self.state, &mut *self.names), index, get_unchecked_mut);
        // SAFETY: the caller initialized the slot.
        unsafe {
            GlobalMut {
                def: slot.def.assume_init_mut(),
                state: slot.state.assume_init_mut(),
                name: slot.name.assume_init_mut(),
            }
        }
    }
    /// The globals, every one written.
    /// # Safety
    /// `write` initialized every slot.
    #[inline]
    pub unsafe fn assume_init(self) -> GlobalChunkMut<'a, 'link> {
        // SAFETY: the caller initialized every slot; MaybeUninit<T> has T's layout.
        unsafe {
            GlobalChunkMut {
                defs: &mut *(self.defs as *mut [MaybeUninit<Definition>] as *mut [Definition]),
                state: &mut *(self.state as *mut [MaybeUninit<GlobalState>] as *mut [GlobalState]),
                names: &mut *(self.names as *mut [MaybeUninit<NamePtr<'link>>] as *mut [NamePtr<'link>]),
            }
        }
    }
}
/// One slot of a `GlobalSpare`.
struct SpareSlot<'s, 'link> {
    def: &'s mut MaybeUninit<Definition>,
    state: &'s mut MaybeUninit<GlobalState>,
    name: &'s mut MaybeUninit<NamePtr<'link>>,
}

impl<'link> GlobalTable<'link> {
    #[inline]
    pub fn new() -> Self {
        Self::default()
    }
    /// A table of standalone records (a copy, for small and test tables).
    pub fn from_vec(globals: Vec<Global<'link>>) -> Self {
        let mut table = Self::with_capacity(globals.len());
        for global in globals {
            table.push(global);
        }
        table
    }
    #[inline]
    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            defs: Vec::with_capacity(capacity),
            state: Vec::with_capacity(capacity),
            names: Vec::with_capacity(capacity),
        }
    }
    #[inline]
    pub fn len(&self) -> usize {
        self.defs.len()
    }
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.defs.is_empty()
    }
    #[inline]
    pub fn capacity(&self) -> usize {
        self.defs.capacity().min(self.state.capacity()).min(self.names.capacity())
    }
    pub fn reserve(&mut self, additional: usize) {
        self.defs.reserve(additional);
        self.state.reserve(additional);
        self.names.reserve(additional);
    }
    pub fn truncate(&mut self, len: usize) {
        self.defs.truncate(len);
        self.state.truncate(len);
        self.names.truncate(len);
    }
    /// The definitions column's address and length: this table's identity, for memos keyed by it.
    #[inline]
    pub fn identity(&self) -> (usize, usize) {
        (self.defs.as_ptr() as usize, self.defs.len())
    }
    /// Move the globals to fresh allocations of the same capacity.
    pub fn refresh(&mut self) {
        fn fresh<T>(column: &mut Vec<T>) {
            let mut fresh = Vec::with_capacity(column.capacity());
            fresh.append(column);
            *column = fresh;
        }
        fresh(&mut self.defs);
        fresh(&mut self.state);
        fresh(&mut self.names);
    }
    #[inline]
    pub fn push(&mut self, global: Global<'link>) -> GlobalId {
        let id = GlobalId::from_u32(self.defs.len() as u32);
        self.defs.push(global.def);
        self.state.push(global.state);
        self.names.push(global.name);
        id
    }
    /// The first `count` slots past the end, to write in place before `set_len`; capacity must cover them.
    pub fn spare_mut(&mut self, count: usize) -> GlobalSpare<'_, 'link> {
        GlobalSpare {
            defs: &mut self.defs.spare_capacity_mut()[..count],
            state: &mut self.state.spare_capacity_mut()[..count],
            names: &mut self.names.spare_capacity_mut()[..count],
        }
    }
    /// # Safety
    /// Every global below `len` is initialized (as through `spare_mut`), and `len` is within capacity.
    pub unsafe fn set_len(&mut self, len: usize) {
        // SAFETY: as the caller guarantees, for each column.
        unsafe {
            self.defs.set_len(len);
            self.state.set_len(len);
            self.names.set_len(len);
        }
    }
    #[inline]
    pub fn get(&self, id: GlobalId) -> GlobalView<'_, 'link> {
        self.at(id.index())
    }
    /// `get`, or `None` past the end.
    #[inline]
    pub fn try_get(&self, id: GlobalId) -> Option<GlobalView<'_, 'link>> {
        (id.index() < self.len()).then(|| self.at(id.index()))
    }
    #[inline]
    pub fn at(&self, index: usize) -> GlobalView<'_, 'link> {
        element!(GlobalView, (&self.defs, &self.state, &self.names), index, get_unchecked)
    }
    #[inline]
    pub fn get_mut(&mut self, id: GlobalId) -> GlobalMut<'_, 'link> {
        self.at_mut(id.index())
    }
    #[inline]
    pub fn at_mut(&mut self, index: usize) -> GlobalMut<'_, 'link> {
        element!(GlobalMut, (&mut self.defs, &mut self.state, &mut self.names), index, get_unchecked_mut)
    }
    #[inline]
    pub fn iter(&self) -> impl ExactSizeIterator<Item = GlobalView<'_, 'link>> + DoubleEndedIterator + Clone {
        let columns = self.defs.iter().zip(&self.state).zip(&self.names);
        columns.map(|((def, state), name)| GlobalView { def, state, name })
    }
    #[inline]
    pub fn iter_range(&self, range: std::ops::Range<usize>) -> impl ExactSizeIterator<Item = GlobalView<'_, 'link>> {
        let columns = self.defs[range.clone()].iter().zip(&self.state[range.clone()]).zip(&self.names[range]);
        columns.map(|((def, state), name)| GlobalView { def, state, name })
    }
    /// The whole table as one writable run.
    #[inline]
    pub fn as_chunk_mut(&mut self) -> GlobalChunkMut<'_, 'link> {
        GlobalChunkMut { defs: &mut self.defs, state: &mut self.state, names: &mut self.names }
    }
    #[inline]
    pub fn iter_mut(&mut self) -> impl ExactSizeIterator<Item = GlobalMut<'_, 'link>> + DoubleEndedIterator {
        let columns = self.defs.iter_mut().zip(&mut self.state).zip(&mut self.names);
        columns.map(|((def, state), name)| GlobalMut { def, state, name })
    }
    #[inline]
    pub fn par_iter(&self) -> impl IndexedParallelIterator<Item = GlobalView<'_, 'link>> {
        let columns = self.defs.par_iter().zip(self.state.par_iter()).zip(self.names.par_iter());
        columns.map(|((def, state), name)| GlobalView { def, state, name })
    }
    #[inline]
    pub fn par_iter_mut(&mut self) -> impl IndexedParallelIterator<Item = GlobalMut<'_, 'link>> {
        let columns = self.defs.par_iter_mut().zip(self.state.par_iter_mut()).zip(self.names.par_iter_mut());
        columns.map(|((def, state), name)| GlobalMut { def, state, name })
    }
    /// Consecutive runs of `size` globals (the last may be shorter), the `n`th starting at global `n * size`.
    #[inline]
    pub fn par_chunks_mut(&mut self, size: usize) -> impl IndexedParallelIterator<Item = GlobalChunkMut<'_, 'link>> {
        use rayon::slice::ParallelSliceMut;
        let columns =
            self.defs.par_chunks_mut(size).zip(self.state.par_chunks_mut(size)).zip(self.names.par_chunks_mut(size));
        columns.map(|((defs, state), names)| GlobalChunkMut { defs, state, names })
    }
}

pub struct Resolution<'link> {
    /// LLD parse-time global insertion ranks, independent of reference rewriting.
    pub lld_symbol_ranks: Vec<usize>,
    pub lazy_definitions: Vec<&'link [u8]>,
    /// The lazy definitions that may spell a default version (`name@@V`):
    /// only these can be another name's versioned alias.
    pub lazy_default_versions: Vec<&'link [u8]>,
    /// Key material shared with parse-time metadata and this link's cache.
    pub name_hash_keys: &'link NameHashKeys,
    pub globals: GlobalTable<'link>,
    /// Each global's address, filled in after layout.
    pub values: GlobalValues,
    /// For each file, maps (symbol index - first_global) to a global index.
    pub file_globals: Vec<&'link mut [GlobalId]>,
    /// Every global by name (see `NameIndex`).
    pub shards: NameIndex<'link>,
    /// Indices of `__start_`/`__stop_` encapsulation globals that resolved
    /// to LinkerDefined, recorded at assignment so gc-sections reads a
    /// short list for roots and collected-marker diagnostics.
    pub start_stop_defined: Vec<GlobalId>,
    /// mold's `--start-stop` markers whose suffix is not their section's
    /// name: `(suffix, output section name)`. Empty without the option.
    pub start_stop_renamed: Vec<(&'link [u8], &'link [u8])>,
    /// `--defsym` aliases of a name the linker makes (`a=__start_foo`),
    /// with that name: each is worth its target's value once laid out.
    pub linker_aliases: Vec<(&'link [u8], &'link [u8])>,
    /// Every `--defsym` alias, sorted. An alias is a symbol of its own, of
    /// size 0 in .symtab and .dynsym, as GNU ld and lld write it.
    pub defsym_aliases: Vec<GlobalId>,
    /// True when at least one regular definition is tentative COMMON. Dynamic
    /// dependency selection uses this to keep its uncommon positional-common
    /// scan completely off ordinary links.
    pub has_common: bool,
    /// Ascending superset of the globals still undefined after resolution,
    /// gathered per shard, so later passes need not scan every global.
    /// Globals appended from `undefined_tail` on are not in the list.
    pub undefined: Vec<GlobalId>,
    pub undefined_tail: usize,
    /// Empty for ordinary one-definition names. Kept out of `Global` so this
    /// correctness state does not enlarge the hot per-symbol record.
    pub positional_history: Vec<PositionalHistory>,
    /// Strong symbol-table references with no regular definition, including
    /// names with no relocation or DSO definition. Dynamic layout's
    /// relocation scan cannot discover those potential imports on its own.
    pub strong_dynamic_references: Vec<GlobalId>,
    /// Script-assigned globals with SHN_ABS symbol-table provenance, ascending.
    /// GNU absolute data words follow it; moving_absolute_assigned preserves
    /// GOT address movement independently of this symbol-table classification.
    pub absolute_assigned: Vec<GlobalId>,
    /// Script values invariant under address movement, independently of SHN_ABS provenance.
    pub fixed_assigned: Vec<GlobalId>,
    /// GNU SHN_ABS expressions whose GOT addresses still move with the image.
    pub moving_absolute_assigned: Vec<GlobalId>,
    /// The type and section of the globals a script assigns outside
    /// SECTIONS (`--defsym x=f+1` among them) where the reference linker
    /// gives them other than a plain script symbol's, ascending by global.
    pub script_symbols: Vec<ScriptSymbol>,
    /// The global each of `bald_dynamic::export_candidate_names` resolves
    /// to, when GC or ICF has already looked them all up; empty
    /// otherwise. The dynamic export scan reuses it.
    pub dso_name_globals: Vec<Option<GlobalId>>,
    pub rejected_symbols: RejectedSymbols,
    /// Actual PROVIDE activation where another assignment obscures the final definition.
    /// Ordinary conditional declarations need no side table or hot Global growth.
    pub active_script_provides: ProvideActivation<'link>,
    /// Late GNU nodes are restored before a full layout rescan, not retained-shape reuse.
    pub inherited_version_nodes: Option<Box<InheritedVersionNodes>>,
    /// Definitions shadowed by script assignments, for their preceding reads and DEFINED tests.
    pub original_script_defs: FxHashMap<GlobalId, Definition>,
    /// LLD retains discarded DSO sizes for SIZE relocations after weak addresses settle to zero.
    pub discarded_dynamic_sizes: FxHashMap<GlobalId, u64>,
    /// LLD archive exclusion localizes symbols without changing their ELF visibility.
    pub excluded_visibility: Option<Box<Vec<(GlobalId, u8)>>>,
    /// What first marked each live section, where the collection kept it.
    pub gc_parents: Option<Box<GcParents>>,
    /// After `--gc-sections`: one bit per global whose definition's section
    /// the sweep discarded (value zero, section dropped). Clear bits and
    /// globals past its end decide nothing.
    pub gc_dead_globals: Vec<u64>,
    pub undefined_assigned: Vec<GlobalId>,
    /// Explicit output section identities for exported script assignments. Absent on ordinary links.
    pub script_sections: Option<Box<FxHashMap<GlobalId, u32>>>,
    /// Exact non-object owners for requested NOCROSSREFS checks; absent otherwise.
    pub cross_ref_sections: Option<Box<CrossRefOwners>>,
    /// The global slots `--wrap` sent to `__wrap_foo` from a reference
    /// spelled `foo`, ascending: debug sections still name `foo` there
    /// (GNU PR 16910). Empty without `--wrap`.
    pub debug_unwraps: Vec<DebugUnwrap>,
}

pub struct InheritedVersionNodes {
    pub base_globals: usize,
    pub originals: Vec<NodeOriginal>,
    pub nodes: Vec<GlobalId>,
}
pub struct NodeOriginal {
    pub global: GlobalId,
    pub definition: Definition,
    pub rank: u8,
    pub value: SymbolValue,
    pub script_symbol: Option<ScriptSymbol>,
}

impl<'link> Resolution<'link> {
    pub fn active_provide(&self, name: &[u8]) -> bool {
        match &self.active_script_provides {
            ProvideActivation::Inactive => return false,
            ProvideActivation::Overrides(names) => {
                if let Some(&active) = names.get(name) {
                    return active;
                }
            }
            ProvideActivation::Resolved => {}
        }
        self.lookup(name).is_some_and(|g| matches!(g.def(), Definition::LinkerDefined))
    }

    pub fn lookup(&self, name: &[u8]) -> Option<GlobalView<'_, 'link>> {
        lookup_gidx(&self.shards, self.name_hash_keys, name).map(|i| self.globals.get(i))
    }

    /// The output section a `__start_`/`__stop_` suffix bounds: the suffix
    /// itself, unless `--start-stop` defined it for another spelling.
    pub fn start_stop_section<'a>(&self, suffix: &'a [u8]) -> &'a [u8]
    where
        'link: 'a,
    {
        start_stop_section_name(&self.start_stop_renamed, suffix)
    }

    pub fn lookup_idx(&self, name: &[u8]) -> Option<GlobalId> {
        lookup_gidx(&self.shards, self.name_hash_keys, name)
    }

    /// `lookup_idx` for a name whose route `h` and keyed identity `c` were
    /// already computed under `name_hash_keys` (as parse-time `GsymMeta` is).
    #[inline]
    pub fn lookup_hashed(&self, h: u64, c: u64, len: usize) -> Option<GlobalId> {
        self.shards.find(shard_of_hash(h), h, c, len).map(GlobalId::from_u32)
    }

    /// How the script assignment that defines `global` is typed and placed.
    #[inline]
    pub fn script_symbol(&self, global: GlobalId) -> Option<&ScriptSymbol> {
        if self.script_symbols.is_empty() {
            return None;
        }
        let at = self.script_symbols.binary_search_by_key(&global, |s| s.global);
        at.ok().map(|at| &self.script_symbols[at])
    }

    #[inline]
    pub fn is_defsym_alias(&self, global: GlobalId) -> bool {
        !self.defsym_aliases.is_empty() && self.defsym_aliases.binary_search(&global).is_ok()
    }

    pub fn defined_ifunc(&self, files: &[bald_input_types::FileRef<'_>], global: GlobalId) -> bool {
        self.globals.get(global).def().section().is_some_and(|origin| {
            files[origin.file.index()].symbols[origin.sym.index()].sym_type() == bald_elf_types::STT_GNU_IFUNC
        })
    }

    /// The COMMON a chain of `--defsym` aliases starting at `name` ends at.
    pub fn aliased_common(&self, name: &'link [u8]) -> Option<GlobalId> {
        let index = self.aliased_layout_target(name)?;
        matches!(self.globals.get(index).def(), Definition::Common { .. } | Definition::DiscardedCommon { .. })
            .then_some(index)
    }

    /// An alias target whose address is assigned during layout.
    pub fn aliased_layout_target(&self, mut name: &'link [u8]) -> Option<GlobalId> {
        for _ in 0..self.linker_aliases.len() {
            let &(_, target) = self.linker_aliases.iter().find(|(alias, _)| *alias == name)?;
            let index = self.lookup_idx(target)?;
            match self.globals.get(index).def() {
                Definition::Common { .. } | Definition::DiscardedCommon { .. } | Definition::Dynamic { .. } => {
                    return Some(index);
                }
                Definition::LinkerDefined => name = target,
                Definition::Section(_)
                | Definition::Absolute { .. }
                | Definition::WeakUndef
                | Definition::DeferredUndef => return None,
            }
        }
        None
    }
}

pub fn lookup_gidx(shards: &NameIndex<'_>, keys: &NameHashKeys, name: &[u8]) -> Option<GlobalId> {
    let h = name_hash(name);
    shards.find(shard_of_hash(h), h, name_confirm(keys, name), name.len()).map(GlobalId::from_u32)
}

/// Intern a linker-injected name (--defsym, -u, alias) into the sharded table, appending a placeholder undefined global if it is new. Used only for the handful of command-line-driven names, after the parallel phase.
pub fn intern_extra<'link>(
    shards: &mut NameIndex<'_>,
    globals: &mut GlobalTable<'link>,
    keys: &NameHashKeys,
    name: &'link [u8],
) -> GlobalId {
    let h = name_hash(name);
    let c = name_confirm(keys, name);
    if let Some(global) = shards.find(shard_of_hash(h), h, c, name.len()) {
        return GlobalId::from_u32(global);
    }
    let g = globals.len() as u32;
    globals.push(Global::undefined(name));
    shards.insert_new(shard_of_hash(h), c, name.len(), g);
    GlobalId::from_u32(g)
}

/// Make `name`, which no global has, another spelling of `target`: `lookup` then answers it with `target`. For `foo@@V`, which defines `foo` for a shared library's reference that no object shares.
pub fn intern_alias(shards: &mut NameIndex<'_>, keys: &NameHashKeys, name: &[u8], target: GlobalId) {
    let h = name_hash(name);
    let c = name_confirm(keys, name);
    if shards.find(shard_of_hash(h), h, c, name.len()).is_none() {
        shards.insert_new(shard_of_hash(h), c, name.len(), target.index() as u32);
    }
}
