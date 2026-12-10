//! Resolution's side tables and small helpers that do not depend on the
//! global records: positional history, global values, script-symbol
//! metadata, cross-reference owners and `__start_`/`__stop_` naming.
use bald_input_types::{FileId, GlobalId, SymbolValue};
use rustc_hash::FxHashMap;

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

const _: () = core::assert!(std::mem::size_of::<PositionalHistory>() == 12);

/// Each global's address, filled in after layout: a column beside the
/// global table's rather than a field of the records, which resolution
/// writes and reads (as a field of the 48-byte record it cost stage-gc x16
/// +1.6 ms and Zed debug +13.6 ms for 16 more bytes). Every global's value
/// is zero until set.
#[derive(Default)]
pub struct GlobalValues(Vec<SymbolValue>);

impl GlobalValues {
    #[inline]
    pub fn get(&self, id: GlobalId) -> SymbolValue {
        self.0.get(id.index()).copied().unwrap_or(SymbolValue::ZERO)
    }

    #[inline]
    pub fn set(&mut self, id: GlobalId, value: SymbolValue) {
        if id.index() >= self.0.len() {
            self.cover(id.index() + 1);
        }
        self.0[id.index()] = value;
    }

    /// Room for `globals` values, zero-filled by fresh pages where it grows.
    pub fn cover(&mut self, globals: usize) {
        if globals > self.0.len() {
            let mut grown: Vec<SymbolValue> = bytemuck::zeroed_vec(globals.max(self.0.len() * 2));
            grown[..self.0.len()].copy_from_slice(&self.0);
            self.0 = grown;
        }
    }

    /// The values set so far: past its end, every value is zero.
    #[inline]
    pub fn as_slice(&self) -> &[SymbolValue] {
        &self.0
    }

    /// Back to zero for every global from `globals` on, as for globals
    /// popped off the table that a later intern could append again.
    pub fn clear_from(&mut self, globals: usize) {
        if let Some(tail) = self.0.get_mut(globals..) {
            tail.fill(SymbolValue::ZERO);
        }
    }

    /// Every global's value, `globals` of them, for a pass that writes them
    /// in order beside the `Global`s.
    pub fn all_mut(&mut self, globals: usize) -> &mut [SymbolValue] {
        self.cover(globals);
        &mut self.0[..globals]
    }
}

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

/// Cold ownership metadata created only for requested cross-reference checks.
pub enum CrossRefTarget {
    Output(u32),
    Named(Box<[u8]>),
}
#[derive(Default)]
pub struct CrossRefOwners {
    pub symbols: FxHashMap<GlobalId, u32>,
    pub named: FxHashMap<GlobalId, Box<[u8]>>,
    pub common: Option<CrossRefTarget>,
    pub tls_common: Option<CrossRefTarget>,
}

/// Conditional assignments retain demand independently of their final value.
#[derive(Default)]
pub enum ProvideActivation<'link> {
    /// Final LinkerDefined state is sufficient without an overriding assignment.
    #[default]
    Resolved,
    /// No PROVIDE was demanded; skip all expression and lookup work.
    Inactive,
    /// Only names whose final definitions obscure their demand need a side table.
    Overrides(Box<FxHashMap<&'link [u8], bool>>),
}

/// One file's global slot that `--wrap` redirected: `offset` counts from
/// the file's `first_global`; `real` is the unwrapped name's global, if any.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DebugUnwrap {
    pub file: u32,
    pub offset: u32,
    pub real: Option<GlobalId>,
}

/// `Resolution::script_sections`' entry for a symbol the script evaluation made absolute.
pub const SCRIPT_ABSOLUTE: u32 = u32::MAX;

/// A script assignment's symbol type and section (see `Resolution::script_symbols`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ScriptSymbol {
    /// GNU ARM function assignments retain their source instruction state.
    pub thumb: bool,
    pub global: GlobalId,
    pub sym_type: u8,
    pub section: ScriptSection,
    /// GNU ld's `x = f`: the global named, whose ppc64 local entry it keeps.
    pub alias: Option<GlobalId>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ScriptSection {
    Evaluated,
    Absolute,
    /// The output section of this global's definition (ld.lld's
    /// `f + 1`, which is relative to `f`'s section).
    RelativeTo(GlobalId),
}

/// `__start_SECNAME` / `__stop_SECNAME` encapsulation symbols: if SECNAME is a valid C identifier, the linker defines them as the bounds of the output
/// section of that name. Returns the section name.
pub fn start_stop_target(name: &[u8]) -> Option<&[u8]> {
    let sec = name.strip_prefix(b"__start_").or_else(|| name.strip_prefix(b"__stop_"))?;
    bald_elf_types::is_c_identifier(sec).then_some(sec)
}

/// The part of a `__start_`/`__stop_` name after the prefix, whatever it is.
pub fn start_stop_suffix(name: &[u8]) -> Option<&[u8]> {
    name.strip_prefix(b"__start_").or_else(|| name.strip_prefix(b"__stop_")).filter(|suffix| !suffix.is_empty())
}

/// The default-visibility names the linker defines at the image's standard
/// bounds when anything names them, a shared library's definition
/// included (LLD's `addReservedSymbols`; GNU ld's default script). An
/// executable defines its own and exports it, as both linkers do.
pub const STANDARD_LINKER_SYMBOLS: [&[u8]; 8] =
    [b"__bss_start", b"end", b"_end", b"etext", b"_etext", b"__etext", b"edata", b"_edata"];

/// What first marked each section a garbage collection kept: a chain of
/// them from a section ends at a root, and is one reason it is live.
pub struct GcParents {
    /// Each file's first section's index in `words`, and their count.
    pub base: Vec<u32>,
    /// `UNKNOWN`, `ROOT`, `SECTION` plus a section's index in `words`, or
    /// `FILE` with the index of a file that keeps the section by itself.
    pub words: Vec<u32>,
}
impl GcParents {
    pub const UNKNOWN: u32 = 0;
    pub const ROOT: u32 = 1;
    pub const SECTION: u32 = 2;
    pub const FILE: u32 = 1 << 31;
}

/// Canonical section identity shared by resolution and final bound metadata.
#[inline]
pub fn start_stop_section_name<'a>(renamed: &[(&'a [u8], &'a [u8])], suffix: &'a [u8]) -> &'a [u8] {
    renamed.iter().find(|(spelled, _)| *spelled == suffix).map_or(suffix, |(_, section)| section)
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
