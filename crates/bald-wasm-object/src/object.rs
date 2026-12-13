pub mod relocations;

use anyhow::{Context, Result, ensure};
use bald_wasm_const_expr::global::GlobalRef;
use relocations::{Relocations, Relocs};

pub const TRAP_BODY: &[u8] = &[0, 0, 0x0b];

/// A trap function that stands in for a missing function, one per symbol:
/// what calls reach, and what a table slot holds when its address is not
/// null (see bald-wasm-imports).
#[derive(Clone, Copy, Debug)]
pub struct Stub {
    /// The reference that names it.
    pub symbol: (usize, usize),
    pub ty: u32,
    /// Whether every reference to its symbol is weak.
    pub weak: bool,
}

#[derive(Clone, Debug)]
pub struct Import<'a> {
    pub module: &'a str,
    pub name: &'a str,
    pub ty: u32,
}

#[derive(Clone, Debug)]
pub struct Symbol<'a> {
    pub kind: u8,
    pub flags: u32,
    pub index: u32,
    pub offset: u64,
    pub size: u64,
    pub alignment: u32,
    pub name: &'a str,
}
impl Symbol<'_> {
    pub fn common(&self) -> bool {
        self.flags & 3 == 3
    }
    pub fn absolute(&self) -> bool {
        self.flags & 0x200 != 0
    }
    pub fn undefined(&self) -> bool {
        self.flags & 0x10 != 0
    }
    pub fn local(&self) -> bool {
        self.flags & 3 == 2
    }
    pub fn weak(&self) -> bool {
        self.flags & 3 == 1
    }
}
#[derive(Clone, Debug)]
pub struct Reloc {
    pub kind: u8,
    pub offset: usize,
    // Symbol/type indices are ULEB32, including in memory64 objects. Keeping
    // their encoded width shrinks each relocation from 32 to 24 bytes on a
    // 64-bit host; widen only when indexing host-side tables.
    pub index: u32,
    pub addend: i64,
}
#[repr(transparent)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TypeIndex(pub u32);
#[repr(transparent)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SymbolIndex(pub u32);
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RelocIndex {
    Type(TypeIndex),
    Symbol(SymbolIndex),
}
impl Reloc {
    #[inline]
    pub fn target(&self) -> RelocIndex {
        if self.kind == 6 {
            RelocIndex::Type(TypeIndex(self.index))
        } else {
            RelocIndex::Symbol(SymbolIndex(self.index))
        }
    }
    #[inline]
    pub fn symbol_index(&self) -> Option<SymbolIndex> {
        match self.target() {
            RelocIndex::Symbol(index) => Some(index),
            RelocIndex::Type(_) => None,
        }
    }
    #[inline]
    pub fn type_index(&self) -> Option<TypeIndex> {
        match self.target() {
            RelocIndex::Type(index) => Some(index),
            RelocIndex::Symbol(_) => None,
        }
    }

    #[inline]
    pub fn index(&self) -> usize {
        self.index as usize
    }

    pub fn width_for(kind: u8) -> usize {
        match kind {
            2 | 5 | 8 | 9 | 13 | 23 | 26 => 4,
            16 | 19 | 22 | 27 => 8,
            14 | 15 | 17 | 18 | 24 | 25 => 10,
            _ => 5,
        }
    }
    pub fn width(&self) -> usize {
        Self::width_for(self.kind)
    }
    pub fn write_value(&self, field: &mut [u8], value: u64) -> Result<()> {
        let width = self.width();
        ensure!(field.len() == width, "invalid relocation field width");
        ensure!(width > 5 || value <= u64::from(u32::MAX), "32-bit relocation overflow");
        if width == 4 {
            field.copy_from_slice(&(value as u32).to_le_bytes());
        } else if width == 8 {
            field.copy_from_slice(&value.to_le_bytes());
        } else if width == 5 {
            let mut last = (value >> 28) as u8;
            if self.signed() && value & (1 << 31) != 0 {
                last |= 0x70;
            }
            field.copy_from_slice(&[
                value as u8 | 0x80,
                (value >> 7) as u8 | 0x80,
                (value >> 14) as u8 | 0x80,
                (value >> 21) as u8 | 0x80,
                last,
            ]);
        } else {
            for (i, byte) in field.iter_mut().enumerate() {
                *byte = ((value >> (i * 7)) & 127) as u8 | if i + 1 < width { 128 } else { 0 };
            }
            if self.signed() && value & (1 << 63) != 0 {
                field[width - 1] |= 0x7e;
            }
        }
        Ok(())
    }
    pub fn signed(&self) -> bool {
        // Type indices also occur in signed heaptype/blocktype immediates.
        // Positive signed encodings are valid unsigned LEBs as well; this
        // preserves both forms when compression crosses the 63/64 boundary.
        matches!(self.kind, 1 | 4 | 6 | 11 | 12 | 15 | 17 | 18 | 21 | 24 | 25)
    }
}
#[repr(transparent)]
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct ChunkMeta(u8);
impl ChunkMeta {
    pub fn aligned(exponent: u32, memory64: bool) -> Result<Self> {
        ensure!(exponent < if memory64 { 64 } else { 32 }, "invalid segment alignment");
        Ok(Self(exponent as u8))
    }
    pub fn require_table_or_got(&mut self) {
        self.0 |= 0x80;
    }
}
#[derive(Clone, Debug)]
pub struct Chunk<'a> {
    pub bytes: &'a [u8],
    // Positions are relative to a section whose encoded size is ULEB32.
    // Alignment exponents are validated below the memory's 32/64-bit width.
    pub start: u32,
    pub alignment_and_flags: ChunkMeta,
    pub retain: bool,
    // Range in the owning object's immutable relocation array.
    pub relocs: std::ops::Range<usize>,
    pub discarded: bool,
    pub tls: bool,
}
impl<'a> Chunk<'a> {
    /// A live, unaligned chunk without relocations or segment flags.
    pub fn new(bytes: &'a [u8], start: u32) -> Self {
        Self {
            bytes,
            start,
            alignment_and_flags: ChunkMeta::default(),
            retain: false,
            relocs: 0..0,
            discarded: false,
            tls: false,
        }
    }

    pub fn alignment(&self) -> u32 {
        u32::from(self.alignment_and_flags.0 & 0x7f)
    }

    pub fn needs_table_or_got(&self) -> bool {
        self.alignment_and_flags.0 & 0x80 != 0
    }
}
/// The member tags in the linking section differ from symbol and import tags.
/// Function, global and tag indices include their corresponding import prefixes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum ComdatKind {
    Data = 0,
    Function = 1,
    Global = 2,
    Tag = 3,
    Custom = 5,
}

#[derive(Debug)]
pub struct Comdat<'a> {
    pub name: &'a str,
    pub entries: Vec<(ComdatKind, u32)>,
}
pub struct Custom<'a> {
    pub name: String,
    pub section: usize,
    pub chunk: Chunk<'a>,
}
#[derive(Default)]
pub struct Object<'a> {
    /// The object file's bytes as read; empty for synthesized objects.
    pub file: &'a [u8],
    /// Extracted from an archive or `--start-lib` group: like wasm-ld, the
    /// garbage collector roots its constructors and retained segments only
    /// once one of its definitions is live.
    pub lazy: bool,
    /// Weak definitions encountered after a shared definition of their name.
    pub shared_weak: Vec<usize>,
    /// Undefined declarations with an explicit import field or module.
    pub import_constraints: Vec<usize>,
    /// References redirected by --wrap or an earlier original IR definition;
    /// their input import fields no longer constrain the resolved symbol.
    pub redirected_imports: Vec<usize>,
    pub relocations: Relocations,
    pub direct_calls: bald_par::Once<Vec<bool>>,
    pub initializer_symbols: bald_par::Once<hashbrown::HashMap<(u8, u32), usize>>,
    pub name: String,
    pub memory64: bool,
    pub type_info: crate::types::InputTypes,
    pub imports: Vec<Import<'a>>,
    pub globals: Vec<Import<'a>>,
    pub tables: Vec<Import<'a>>,
    pub table_types: Vec<crate::table_type::TableType>,
    pub defined_globals: Vec<Chunk<'a>>,
    pub global_types: Vec<u32>,
    pub global_refs: Vec<Vec<GlobalRef>>,
    pub tag_imports: Vec<Import<'a>>,
    pub tags: Vec<u32>,
    pub discarded_tags: Vec<bool>,
    pub functions: Vec<u32>,
    pub code: Vec<Chunk<'a>>,
    /// A function-index relocation follows a ref.func opcode in code.
    pub code_ref_funcs: bool,
    /// A custom-section relocation names a type, which type pruning must keep.
    pub custom_type_relocs: bool,
    pub data: Vec<Chunk<'a>>,
    pub data_passive: Vec<bool>,
    pub runtime_data_segments: Vec<bool>,
    pub code_data_refs: Vec<Vec<(usize, usize)>>,
    pub elements: Vec<Option<crate::elements::Element>>,
    pub runtime_element_segments: bool,
    pub code_element_refs: Vec<Vec<(usize, usize)>>,
    pub data_names: Vec<&'a str>,
    pub data_strings: Vec<bool>,
    pub symbols: Vec<Symbol<'a>>,
    /// Global insertion ranks from archive/bitcode replay; empty for native-only links.
    pub symbol_ranks: Vec<usize>,
    /// Insertion cursor when this object's symbols finished parsing in replay.
    pub symbol_end_rank: Option<usize>,
    pub constructors: Vec<(u32, usize)>,
    pub comdats: Vec<Comdat<'a>>,
    pub rejected_comdats: hashbrown::HashSet<String>,
    pub features: Vec<(FeaturePolicy, String)>,
    pub exports: Vec<(String, u32)>,
    /// Initialized by GC, after signature resolution has removed losing exports.
    pub export_names: bald_par::Once<hashbrown::HashMap<u32, usize>>,
    pub custom: Vec<Custom<'a>>,
    pub producers: Vec<(String, String, String)>,
    /// Debug names ready for lookup. Construct the table with
    /// [`DebugNamesBuilder::finish`](bald_wasm_binary::debug_names::DebugNamesBuilder::finish).
    pub debug_names: crate::debug_names::DebugNames<'a>,
}
impl<'a> Object<'a> {
    pub fn symbol_rank(&self, object: usize, symbol: usize) -> (usize, usize) {
        match self.symbol_ranks.get(symbol).copied() {
            Some(rank) if rank != usize::MAX => (0, rank * 2 + 1),
            _ => (object + 1, symbol),
        }
    }

    pub fn implicit_table_rank(&self, object: usize) -> (usize, usize) {
        self.symbol_end_rank.map_or((object + 1, self.symbols.len()), |rank| (0, rank * 2))
    }

    #[inline]
    pub fn relocs(&self, chunk: &Chunk<'_>) -> Relocs<'_> {
        self.relocations.slice(chunk.relocs.clone())
    }

    /// Each R_WASM_TYPE_INDEX_LEB relocation's function (code chunk) and
    /// type index, in order, from one pass over the relocations.
    pub fn type_relocs(&self, mut f: impl FnMut(usize, u32)) {
        if self.relocations.is_empty() || self.code.is_empty() {
            return;
        }
        // A handful of membership checks avoid bisection and lookup state.
        if self.code.len() <= 4 {
            self.relocations.each_type_index(|position, index| {
                if let Some(owner) = self.code.iter().position(|c| c.relocs.contains(&position)) {
                    f(owner, index);
                }
            });
            return;
        }
        let (mut owner, mut end, mut next) = (None, 0, 0);
        self.relocations.each_type_index(|position, index| {
            // Positions increase and parsed chunks own disjoint ranges. Cache
            // owned runs and unowned prefixes/tails without changing interior lookups.
            if position < end {
                if let Some(owner) = owner {
                    f(owner, index);
                }
                return;
            }
            let mut at = 0;
            let chunk = match self.code.get(next) {
                Some(c) if c.relocs.contains(&position) => Some(next),
                _ => {
                    let found = type_reloc_owner(&self.code, position);
                    at = found.1;
                    found.0
                }
            };
            if let Some(chunk) = chunk {
                owner = Some(chunk);
                end = self.code[chunk].relocs.end;
                next = chunk + 1;
                f(chunk, index);
            } else {
                owner = None;
                end = position + 1;
                if at == self.code.len() {
                    if self.code.iter().all(|c| c.relocs.end <= position) {
                        end = usize::MAX;
                    }
                } else if at == 0 {
                    end = self
                        .code
                        .iter()
                        .filter(|c| !c.relocs.is_empty() && c.relocs.start > position)
                        .map(|c| c.relocs.start)
                        .min()
                        .unwrap_or(usize::MAX);
                }
            }
        });
    }
    pub fn runtime_elements(&self) -> impl Iterator<Item = (usize, &crate::elements::Element)> {
        self.elements
            .iter()
            .enumerate()
            .filter_map(|(i, e)| self.runtime_element_segments.then_some(e.as_ref()).flatten().map(|e| (i, e)))
    }
    pub fn runtime_data(&self, index: usize) -> bool {
        self.runtime_data_segments[index]
    }
    pub fn modern_types(&self) -> bool {
        self.type_info.modern
            || self.features.iter().any(|(policy, name)| {
                *policy == FeaturePolicy::Used
                    && matches!(name.as_str(), "gc" | "typed-function-references" | "function-references")
            })
    }
    /// ref.func needs declarations even with only the reference-types feature,
    /// independently of the GC/typed-reference data-segment policy.
    pub fn declares_functions(&self) -> bool {
        self.code_ref_funcs || self.modern_types()
    }
    /// Address-only declarations need not have the selected definition's type.
    /// Function-index LEB relocations require it for module validation, matching
    /// LLD's direct-call classification (including references outside code).
    pub fn is_called_directly(&self, symbol: usize) -> bool {
        // Relocation symbol coordinates remain stable across signature repair
        // and wrap aliases; appended trap bodies introduce no relocations.
        self.direct_calls
            .get_or_init(|| {
                let mut marks = vec![false; self.symbols.len()];
                for rel in self.relocations.slice(0..self.relocations.len()) {
                    if rel.kind == 0 {
                        marks[rel.index()] = true;
                    }
                }
                for (_, element) in self.runtime_elements() {
                    for value in &element.values {
                        for &(kind, si) in &value.symbols {
                            if kind == 0 {
                                marks[si as usize] = true;
                            }
                        }
                    }
                }
                for (gi, refs) in self.global_refs.iter().enumerate() {
                    for reference in refs.iter().filter(|r| r.kind == 0) {
                        if let Ok(si) = self.global_symbol(gi, reference) {
                            marks[si] = true;
                        }
                    }
                }
                marks
            })
            .get(symbol)
            .copied()
            .unwrap_or(false)
    }

    /// Explicit relocations own their operands; input bytes can be placeholders.
    pub fn global_symbol(&self, global: usize, reference: &GlobalRef) -> Result<usize> {
        if let Some(rel) =
            self.relocs(&self.defined_globals[global]).iter().find(|rel| rel.offset == reference.start && rel.kind != 6)
        {
            return Ok(rel.index());
        }
        self.initializer_symbol(reference)
    }

    pub fn initializer_symbol(&self, reference: &GlobalRef) -> Result<usize> {
        self.initializer_symbols
            .get_or_init(|| {
                let mut index = hashbrown::HashMap::new();
                for (si, symbol) in self.symbols.iter().enumerate() {
                    index.entry((symbol.kind, symbol.index)).or_insert(si);
                }
                index
            })
            .get(&(reference.kind, reference.index))
            .copied()
            .context("global initializer reference has no linking symbol")
    }
    /// The first explicit name of a function, including imported functions.
    /// Small export lists cost less to scan than to index.
    pub fn export_name(&self, function: u32) -> Option<&str> {
        if self.exports.len() <= 8 {
            return self.exports.iter().find(|(_, index)| *index == function).map(|(name, _)| name.as_str());
        }
        let names = self.export_names.get_or_init(|| {
            let mut names = hashbrown::HashMap::with_capacity(self.exports.len());
            for (at, &(_, index)) in self.exports.iter().enumerate() {
                names.entry(index).or_insert(at);
            }
            names
        });
        Some(self.exports[*names.get(&function)?].0.as_str())
    }

    pub fn discarded(&self, s: &Symbol) -> bool {
        if self.comdats.is_empty() {
            return false;
        }
        if s.undefined() || s.common() || s.absolute() {
            return false;
        }
        match s.kind {
            0 => self.code[s.index as usize - self.imports.len()].discarded,
            1 => self.data[s.index as usize].discarded,
            2 => self.defined_globals[s.index as usize - self.globals.len()].discarded,
            4 => self.discarded_tags[s.index as usize - self.tag_imports.len()],
            _ => false,
        }
    }

    /// Whether a COMDAT group is currently discarded, judged by its first entry.
    pub fn comdat_discarded(&self, group: &Comdat<'_>) -> Option<bool> {
        let &(kind, index) = group.entries.first()?;
        let index = index as usize;
        Some(match kind {
            ComdatKind::Data => self.data.get(index)?.discarded,
            ComdatKind::Function => self.code.get(index.checked_sub(self.imports.len())?)?.discarded,
            ComdatKind::Global => self.defined_globals.get(index.checked_sub(self.globals.len())?)?.discarded,
            ComdatKind::Tag => *self.discarded_tags.get(index.checked_sub(self.tag_imports.len())?)?,
            ComdatKind::Custom => self.custom.iter().find(|c| c.section == index)?.chunk.discarded,
        })
    }
}

// Keep the rare bisection/linear fallback independent of the scan's cache
// state, so unordered inputs retain the original tight range-search loop.
#[inline(never)]
fn type_reloc_owner(code: &[Chunk<'_>], position: usize) -> (Option<usize>, usize) {
    let at = code.partition_point(|c| c.relocs.end <= position);
    let owner = match code.get(at) {
        Some(c) if c.relocs.contains(&position) => Some(at),
        _ => code.iter().position(|c| c.relocs.contains(&position)),
    };
    (owner, at)
}

/// What an object's `target_features` entry says of a feature.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FeaturePolicy {
    /// `+`: the object may use it.
    Used,
    /// `-`: the object must not be linked with code that uses it.
    Disallowed,
}

impl FeaturePolicy {
    /// The policy a `target_features` prefix byte spells.
    pub fn from_prefix(prefix: u8) -> Option<Self> {
        match prefix {
            b'+' => Some(Self::Used),
            b'-' => Some(Self::Disallowed),
            _ => None,
        }
    }
}

/// A global import's module in the dynamic-linking ABI: an address the
/// loader puts in the GOT.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GotModule {
    /// `GOT.mem`: a data address.
    Mem,
    /// `GOT.func`: a function's table index.
    Func,
}

impl GotModule {
    pub const fn name(self) -> &'static str {
        match self {
            Self::Mem => "GOT.mem",
            Self::Func => "GOT.func",
        }
    }
    /// The GOT module an import names, if it names one.
    pub fn of(module: &str) -> Option<Self> {
        match module {
            "GOT.mem" => Some(Self::Mem),
            "GOT.func" => Some(Self::Func),
            _ => None,
        }
    }
}

#[test]
fn packed_metadata_and_zero_indices() {
    for exponent in 0..64 {
        let mut c = Chunk::new(&[], 0);
        c.alignment_and_flags = ChunkMeta::aligned(exponent, true).unwrap();
        assert!(!c.needs_table_or_got());
        c.alignment_and_flags.require_table_or_got();
        assert!(c.needs_table_or_got());
        assert_eq!(c.alignment(), exponent);
    }
    assert!(ChunkMeta::aligned(32, false).is_err());
    assert!(ChunkMeta::aligned(64, true).is_err());
    let mut r = Reloc { kind: 6, index: 0, offset: 0, addend: 0 };
    assert_eq!(r.type_index(), Some(TypeIndex(0)));
    assert_eq!(r.symbol_index(), None);
    r.kind = 9;
    assert_eq!(r.symbol_index(), Some(SymbolIndex(0)));
    assert_eq!(r.type_index(), None);
}

#[test]
fn explicit_export_names_keep_the_first_alias_even_for_sparse_indices() {
    for count in [2, 32] {
        let mut object = Object::default();
        object.exports.push(("first".into(), u32::MAX));
        object.exports.extend((0..count).map(|i| (i.to_string(), i)));
        object.exports.push(("second".into(), u32::MAX));
        assert_eq!(object.export_name(u32::MAX), Some("first"));
        assert_eq!(object.export_name(0), Some("0"));
        assert_eq!(object.export_name(count), None);
    }
}
