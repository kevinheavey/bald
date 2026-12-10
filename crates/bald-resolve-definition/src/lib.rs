//! A global symbol's resolved definition, and the 16-byte cell the global
//! table's definitions column stores it in.
use bald_input_types::{DsoId, FileId, InputSymbolId, SymbolId};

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

// Standalone records and side tables hold whole definitions, so keep the
// typed dynamic-provider state from growing them.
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

/// The cell's first eight bytes: an inline word, or the box's pointer (kept
/// as a pointer so it keeps its provenance).
#[derive(Clone, Copy)]
union Word {
    int: u64,
    ptr: *mut Definition,
}

/// One `Definition` in 16 bytes, for the global table's definitions column
/// (scanned whole by GC, flag and layout passes): `Section`, `Common` with a
/// power-of-two alignment, `LinkerDefined`, `WeakUndef`, `DeferredUndef`,
/// `Dynamic` and `DiscardedCommon` inline; `Absolute` and any other `Common`
/// in an owned box. Made by `encode`, read by `decode`, which round-trip
/// every value exactly.
pub struct DefCell {
    /// `Section`: file index << 32 | symbol index; else the size, or the box.
    word: Word,
    /// `Dynamic`: the source.
    extra: u32,
    /// `Common`: log2 of the alignment; `Dynamic`: the symbol type.
    small: u8,
    /// `Dynamic`: weak.
    flag: u8,
    tag: u8,
    _pad: u8,
}
const _: [(); 16] = [(); std::mem::size_of::<DefCell>()];

const SECTION: u8 = 0;
const COMMON: u8 = 1;
const LINKER_DEFINED: u8 = 2;
const WEAK_UNDEF: u8 = 3;
const DEFERRED_UNDEF: u8 = 4;
const DYNAMIC: u8 = 5;
const DISCARDED_COMMON: u8 = 6;
const BOXED: u8 = u8::MAX;

// SAFETY: a boxed cell owns its `Definition` exclusively (no other pointer to
// the box exists, and `Clone` boxes a copy), and `Definition` is plain data,
// so the cell may move between threads as a `Box<Definition>` may.
unsafe impl Send for DefCell {}
// SAFETY: as for `Send`; a shared cell only reads its box.
unsafe impl Sync for DefCell {}

impl DefCell {
    #[inline(always)]
    const fn inline(tag: u8, word: u64, extra: u32, small: u8, flag: u8) -> Self {
        Self { word: Word { int: word }, extra, small, flag, tag, _pad: 0 }
    }
    #[cold]
    #[inline(never)]
    fn boxed(def: Definition) -> Self {
        let ptr = Box::into_raw(Box::new(def));
        Self { word: Word { ptr }, extra: 0, small: 0, flag: 0, tag: BOXED, _pad: 0 }
    }
    #[inline(always)]
    fn word(&self) -> u64 {
        // SAFETY: inline cells write `int`, and every bit pattern is a valid u64.
        unsafe { self.word.int }
    }
    #[cold]
    #[inline(never)]
    fn unbox(&self) -> Definition {
        assert!(self.tag == BOXED, "a definition cell is inline or boxed");
        // SAFETY: a BOXED cell's `ptr` came from `Box::into_raw`, and the cell still owns it.
        unsafe { *self.word.ptr }
    }
}

impl Drop for DefCell {
    #[inline]
    fn drop(&mut self) {
        if self.tag == BOXED {
            // SAFETY: a BOXED cell's `ptr` came from `Box::into_raw`, and this cell owns it.
            drop(unsafe { Box::from_raw(self.word.ptr) });
        }
    }
}

impl Clone for DefCell {
    #[inline]
    fn clone(&self) -> Self {
        if self.tag == BOXED {
            Self::boxed(self.unbox())
        } else {
            Self::inline(self.tag, self.word(), self.extra, self.small, self.flag)
        }
    }
}

/// `def`'s cell.
#[inline]
pub fn encode(def: &Definition) -> DefCell {
    let tag = |tag| DefCell::inline(tag, 0, 0, 0, 0);
    match *def {
        Definition::Section(at) => {
            DefCell::inline(SECTION, u64::from(at.file.get()) << 32 | u64::from(at.sym.get()), 0, 0, 0)
        }
        Definition::Common { size, align } if align.is_power_of_two() => {
            DefCell::inline(COMMON, size, 0, align.trailing_zeros() as u8, 0)
        }
        Definition::LinkerDefined => tag(LINKER_DEFINED),
        Definition::WeakUndef => tag(WEAK_UNDEF),
        Definition::DeferredUndef => tag(DEFERRED_UNDEF),
        Definition::Dynamic { source, sym_type, size, weak } => {
            DefCell::inline(DYNAMIC, size, source.0, sym_type, weak.into())
        }
        Definition::DiscardedCommon { size } => DefCell::inline(DISCARDED_COMMON, size, 0, 0, 0),
        Definition::Common { .. } | Definition::Absolute { .. } => DefCell::boxed(*def),
    }
}

/// The definition `encode` stored in `cell`.
#[inline]
pub fn decode(cell: &DefCell) -> Definition {
    let word = cell.word();
    match cell.tag {
        SECTION => {
            let (file, sym) = (FileId::from_u32((word >> 32) as u32), SymbolId::from_u32(word as u32));
            Definition::Section(InputSymbolId::new(file, sym))
        }
        COMMON => Definition::Common { size: word, align: 1 << cell.small },
        LINKER_DEFINED => Definition::LinkerDefined,
        WEAK_UNDEF => Definition::WeakUndef,
        DEFERRED_UNDEF => Definition::DeferredUndef,
        DYNAMIC => {
            let (source, sym_type, weak) = (DynamicSource(cell.extra), cell.small, cell.flag != 0);
            Definition::Dynamic { source, sym_type, size: word, weak }
        }
        DISCARDED_COMMON => Definition::DiscardedCommon { size: word },
        _ => cell.unbox(),
    }
}

#[cfg(test)]
mod tests {
    use super::{BOXED, DefCell, Definition, DynamicSource, decode, encode};
    use bald_input_types::{DsoId, InputSymbolId};

    fn every_edge() -> Vec<Definition> {
        let section =
            |file: u32, sym: u32| Definition::Section(InputSymbolId::from_usize_unchecked(file as usize, sym as usize));
        let dynamic = |source, sym_type, size, weak| Definition::Dynamic { source, sym_type, size, weak };
        let absolute =
            |value, size, sym_type, version_name| Definition::Absolute { value, size, sym_type, version_name };
        vec![
            section(0, 0),
            section(u32::MAX, u32::MAX),
            section(u32::MAX, 0),
            section(0, u32::MAX),
            section(7, 123_456),
            Definition::Common { size: 0, align: 1 },
            Definition::Common { size: u64::MAX, align: 1 << 63 },
            Definition::Common { size: 24, align: 16 },
            Definition::Common { size: 5, align: 3 },
            Definition::Common { size: 5, align: 0 },
            Definition::Common { size: u64::MAX, align: u64::MAX },
            Definition::LinkerDefined,
            Definition::WeakUndef,
            Definition::DeferredUndef,
            absolute(0, 0, 0, false),
            absolute(u64::MAX, u64::MAX, u8::MAX, true),
            absolute(0x1234, 8, 2, false),
            dynamic(DynamicSource::UNRESOLVED, 0, 0, false),
            dynamic(DynamicSource::provider(DsoId::from_u32(u32::MAX - 1)), u8::MAX, u64::MAX, true),
            dynamic(DynamicSource::provider(DsoId::from_u32(0)), 2, 40, false),
            Definition::DiscardedCommon { size: 0 },
            Definition::DiscardedCommon { size: u64::MAX },
        ]
    }

    #[test]
    fn every_definition_round_trips() {
        for def in every_edge() {
            let cell = encode(&def);
            assert_eq!(format!("{:?}", decode(&cell)), format!("{def:?}"));
            assert_eq!(format!("{:?}", decode(&cell.clone())), format!("{def:?}"));
            let boxed = matches!(def, Definition::Absolute { .. })
                || matches!(def, Definition::Common { align, .. } if !align.is_power_of_two());
            assert_eq!(cell.tag == BOXED, boxed, "{def:?}");
        }
    }

    #[test]
    fn replacing_a_boxed_cell_frees_its_box() {
        let edges = every_edge();
        let mut cells: Vec<DefCell> = edges.iter().map(encode).collect();
        for (cell, def) in cells.iter_mut().zip(edges.iter().rev()) {
            *cell = encode(def);
        }
        for (cell, def) in cells.iter().zip(edges.iter().rev()) {
            assert_eq!(format!("{:?}", decode(cell)), format!("{def:?}"));
        }
    }
}
