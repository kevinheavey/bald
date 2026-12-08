//! The record resolution keeps for each global name: its definition, value
//! and binding state, and the table that holds every global's.
use bald_elf_types::{STB_GLOBAL, STB_WEAK, STT_NOTYPE};
use bald_input_types::{DsoId, FileId, GlobalId, InputSymbolId, SymbolValue};

pub mod table;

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
#[derive(Clone, Copy)]
pub struct Global<'link> {
    name_start: bald_global_name::NamePtr<'link>,
    name_len: u32,
    /// Origin of a non-weak undefined reference, if one was seen, as
    /// `strong_ref()` encodes it: 0 none, 1 forced, 2 expression, else file + 3.
    strong: u32,
    def: Definition,
    /// Absolute address, filled in after layout.
    value: SymbolValue,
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

/// One-byte UNIQUE history: selected, absent, or the first losing file. Large file ordinals use the diagnostic-only provenance map.
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct UniqueState(u8);
impl UniqueState {
    pub const NONE: Self = Self(0);
    pub const SELECTED: Self = Self(1);
    pub fn lost(file: usize) -> Self {
        Self(file.saturating_add(2).min(u8::MAX as usize) as u8)
    }
    pub const fn is_lost(self) -> bool {
        self.0 >= 2
    }
    pub const fn lost_file(self) -> Option<usize> {
        if self.0 >= 2 && self.0 != u8::MAX { Some(self.0 as usize - 2) } else { None }
    }
    pub const fn encode(self) -> u8 {
        self.0
    }
    /// Every byte represents absent, selected, an inline ordinal, or overflow.
    pub const fn decode(value: u8) -> Self {
        Self(value)
    }
}

/// Whether COMDAT discarded any definition, including a weak one.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum LostCopy {
    None,
    Strong,
    Unique,
    Weak,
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
const _: [(); 56] = [(); std::mem::size_of::<Global<'static>>()];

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

/// Sparse regular-object history that final global resolution deliberately forgets but positional `--as-needed` selection still needs.
#[derive(Clone, Copy, Debug)]
pub enum PositionalHistory {
    /// A strong reference preceded the name's first regular definition.
    Demand { global: GlobalId, file: FileId },
    /// A winning weak definition was later displaced by a stronger one.
    WeakDefinition { global: GlobalId, file: FileId },
    /// A winning COMMON definition was later displaced by a strong one.
    /// COMMON does not retain a source symbol; its file is recovered lazily.
    CommonDefinition {
        global: GlobalId,
        /// A displaced COMMON copy's alignment: log2 + 1, or zero when its
        /// initialized provider determines alignment. Fits existing padding.
        copy_alignment: u8,
    },
}

const _: () = assert!(std::mem::size_of::<PositionalHistory>() == 12);

impl<'link> Global<'link> {
    #[inline]
    pub fn def(&self) -> Definition {
        self.def
    }
    /// Where `def` reads from, as a prefetch target only.
    #[inline]
    pub fn def_for_prefetch(&self) -> &impl Sized {
        &self.def
    }
    /// Where `symbol_value` reads from, as a prefetch target only.
    #[inline]
    pub fn value_for_prefetch(&self) -> &impl Sized {
        &self.value
    }
    #[inline]
    pub fn set_def(&mut self, def: Definition) {
        self.def = def;
    }
    /// The definition, value and rank an alias of this global takes.
    #[inline]
    pub fn resolution(&self) -> (Definition, SymbolValue, u8) {
        (self.def, self.value, self.rank)
    }
    /// Take another global's definition, value and rank (an alias's binding).
    #[inline]
    pub fn set_resolution(&mut self, def: Definition, value: SymbolValue, rank: u8) {
        (self.def, self.value, self.rank) = (def, value, rank);
    }
    #[inline]
    pub fn symbol_value(&self) -> SymbolValue {
        self.value
    }
    #[inline]
    pub fn set_symbol_value(&mut self, value: SymbolValue) {
        self.value = value;
    }
    #[inline]
    pub fn rank(&self) -> u8 {
        self.rank
    }
    #[inline]
    pub fn set_rank(&mut self, rank: u8) {
        self.rank = rank;
    }
    #[inline]
    pub fn undef_type(&self) -> u8 {
        self.undef_type
    }
    #[inline]
    pub fn set_undef_type(&mut self, undef_type: u8) {
        self.undef_type = undef_type;
    }
    #[inline]
    pub fn set_visibility(&mut self, visibility: u8) {
        self.visibility = visibility;
    }
    #[inline]
    pub fn tls(&self) -> u8 {
        self.tls
    }
    #[inline]
    pub fn set_tls(&mut self, tls: u8) {
        self.tls = tls;
    }
    #[inline]
    pub fn lost_copy(&self) -> LostCopy {
        self.lost_copy
    }
    #[inline]
    pub fn set_lost_copy(&mut self, lost_copy: LostCopy) {
        self.lost_copy = lost_copy;
    }
    #[inline]
    pub fn version_alias(&self) -> bool {
        self.version_alias
    }
    #[inline]
    pub fn set_version_alias(&mut self, version_alias: bool) {
        self.version_alias = version_alias;
    }
    #[inline]
    pub fn variant_cc(&self) -> bool {
        self.variant_cc
    }
    #[inline]
    pub fn set_variant_cc(&mut self, variant_cc: bool) {
        self.variant_cc = variant_cc;
    }
    #[inline]
    pub fn unique(&self) -> UniqueState {
        self.unique
    }
    #[inline]
    pub fn set_unique(&mut self, unique: UniqueState) {
        self.unique = unique;
    }
    #[inline]
    pub fn value(&self) -> Option<u64> {
        (!matches!(self.def, Definition::DeferredUndef)).then(|| self.value.resolved_value())
    }

    #[inline]
    pub fn name(&self) -> &'link [u8] {
        // SAFETY: the pair was produced together by `NamePtr::new`.
        unsafe { self.name_start.get(self.name_len) }
    }
    #[inline]
    pub fn set_name(&mut self, name: &'link [u8]) {
        (self.name_start, self.name_len) = bald_global_name::NamePtr::new(name);
    }
    #[inline]
    pub fn strong_ref(&self) -> Option<StrongReference> {
        match self.strong {
            0 => None,
            1 => Some(StrongReference::Forced),
            2 => Some(StrongReference::Expression),
            file => Some(StrongReference::File(FileId::from_u32(file - 3))),
        }
    }
    #[inline]
    pub fn set_strong_ref(&mut self, reference: Option<StrongReference>) {
        self.strong = match reference {
            None => 0,
            Some(StrongReference::Forced) => 1,
            Some(StrongReference::Expression) => 2,
            Some(StrongReference::File(file)) => file.get().checked_add(3).expect("input file index overflow"),
        };
    }

    #[inline]
    pub fn undefined(name: &'link [u8]) -> Self {
        let (name_start, name_len) = bald_global_name::NamePtr::new(name);
        Self {
            name_start,
            name_len,
            strong: 0,
            def: Definition::WeakUndef,
            value: SymbolValue::ZERO,
            rank: RANK_UNDEF,
            undef_type: STT_NOTYPE,
            visibility: 0,
            tls: 0,
            lost_copy: LostCopy::None,
            version_alias: false,
            variant_cc: false,
            unique: UniqueState::NONE,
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
        if self.lost_copy == LostCopy::Unique {
            bald_elf_types::STB_GNU_UNIQUE
        } else if self.strong_ref().is_some() {
            bald_elf_types::STB_GLOBAL
        } else {
            bald_elf_types::STB_WEAK
        }
    }

    pub fn unresolved_type(&self) -> u8 {
        self.undef_type & 15
    }

    pub fn set_unresolved_type(&mut self, kind: u8) {
        self.undef_type = (self.undef_type & 0xf0) | (kind & 15);
    }

    /// LLD excludes archives by locality, without changing published visibility.
    pub fn hide_archive(&mut self) {
        if self.undef_type & 0x40 == 0 {
            self.undef_type |= 0x40 | ((self.visibility() & 3) << 4);
        }
        self.visibility = merge_visibility(self.visibility(), 2);
    }

    pub fn archive_visibility(&self) -> Option<u8> {
        (self.undef_type & 0x40 != 0).then_some((self.undef_type >> 4) & 3)
    }

    /// LLD preserves STT_COMMON even after allocating the tentative definition.
    #[inline]
    pub fn common_type(&self, lld: bool) -> u8 {
        if self.tls & TLS_COMMON != 0 {
            bald_elf_types::STT_TLS
        } else if lld && self.unresolved_type() == bald_elf_types::STT_COMMON {
            bald_elf_types::STT_COMMON
        } else {
            bald_elf_types::STT_OBJECT
        }
    }

    pub fn visibility(&self) -> u8 {
        self.visibility
    }

    /// The `st_info` this global writes for its defining symbol's: a
    /// `--defsym` alias of a weak definition, the one strong global a weak
    /// symbol defines, is GLOBAL, as in GNU ld and lld.
    pub fn defined_info(&self, st_info: u8) -> u8 {
        match (self.rank, st_info >> 4) {
            (RANK_WEAK, STB_GLOBAL) => (STB_WEAK << 4) | (st_info & 0xf),
            (RANK_STRONG, STB_WEAK) => (STB_GLOBAL << 4) | (st_info & 0xf),
            _ => st_info,
        }
    }
}

pub const RANK_UNDEF: u8 = 0;
pub const RANK_WEAK: u8 = 1;
pub const RANK_COMMON: u8 = 2;
pub const RANK_STRONG: u8 = 3;

/// ELF combines visibility by constraint rather than by binding strength or numeric encoding: INTERNAL is strongest, then HIDDEN, PROTECTED and DEFAULT.
pub fn merge_visibility(current: u8, incoming: u8) -> u8 {
    let strength = |visibility| match visibility {
        1 => 3, // STV_INTERNAL
        2 => 2, // STV_HIDDEN
        3 => 1, // STV_PROTECTED
        _ => 0, // STV_DEFAULT
    };
    if strength(incoming) > strength(current) { incoming } else { current }
}

pub fn visibility_name(visibility: u8) -> &'static str {
    match visibility {
        1 => "internal",
        2 => "hidden",
        3 => "protected",
        _ => "default-visible",
    }
}
