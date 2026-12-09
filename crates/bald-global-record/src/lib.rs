//! The record resolution keeps for each global name: its definition, value
//! and binding state, and the table that holds every global's.
use bald_input_types::{DsoId, FileId, GlobalId, InputSymbolId};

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
