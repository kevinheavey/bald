//! Sharded global symbol resolution in deterministic input order.
//! Per-file dense maps let relocations reference globals without hashing names.

use bald_global_record::{Definition, PositionalHistory};
use bald_global_table::Global;
use bald_input_name::NameHashKeys;
use bald_input_types::{GlobalId, SymbolValue};
use rustc_hash::FxHashMap;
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

pub struct Resolution<'link> {
    /// LLD parse-time global insertion ranks, independent of reference rewriting.
    pub lld_symbol_ranks: Vec<usize>,
    pub lazy_definitions: Vec<&'link [u8]>,
    /// The lazy definitions that may spell a default version (`name@@V`):
    /// only these can be another name's versioned alias.
    pub lazy_default_versions: Vec<&'link [u8]>,
    /// Key material shared with parse-time metadata and this link's cache.
    pub name_hash_keys: &'link NameHashKeys,
    pub globals: bald_global_table::GlobalTable<'link>,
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

/// One file's global slot that `--wrap` redirected: `offset` counts from
/// the file's `first_global`; `real` is the unwrapped name's global, if any.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DebugUnwrap {
    pub file: u32,
    pub offset: u32,
    pub real: Option<GlobalId>,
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

    pub fn lookup(&self, name: &[u8]) -> Option<bald_global_table::GlobalRef<'_, 'link>> {
        lookup_gidx(&self.shards, self.name_hash_keys, name).map(|i| self.globals.at(i.index()))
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
        self.globals.at(global.index()).def().section().is_some_and(|origin| {
            files[origin.file.index()].symbols[origin.sym.index()].sym_type() == bald_elf_types::STT_GNU_IFUNC
        })
    }

    /// The COMMON a chain of `--defsym` aliases starting at `name` ends at.
    pub fn aliased_common(&self, name: &'link [u8]) -> Option<GlobalId> {
        let index = self.aliased_layout_target(name)?;
        matches!(self.globals.at(index.index()).def(), Definition::Common { .. } | Definition::DiscardedCommon { .. })
            .then_some(index)
    }

    /// An alias target whose address is assigned during layout.
    pub fn aliased_layout_target(&self, mut name: &'link [u8]) -> Option<GlobalId> {
        for _ in 0..self.linker_aliases.len() {
            let &(_, target) = self.linker_aliases.iter().find(|(alias, _)| *alias == name)?;
            let index = self.lookup_idx(target)?;
            match self.globals.at(index.index()).def() {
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

pub fn lookup_gidx(shards: &NameIndex<'_>, keys: &NameHashKeys, name: &[u8]) -> Option<GlobalId> {
    let h = name_hash(name);
    shards.find(shard_of_hash(h), h, name_confirm(keys, name), name.len()).map(GlobalId::from_u32)
}

/// Intern a linker-injected name (--defsym, -u, alias) into the sharded table, appending a placeholder undefined global if it is new. Used only for the handful of command-line-driven names, after the parallel phase.
pub fn intern_extra<'link>(
    shards: &mut NameIndex<'_>,
    globals: &mut bald_global_table::GlobalTable<'link>,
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

/// `__start_SECNAME` / `__stop_SECNAME` encapsulation symbols: if SECNAME is a valid C identifier, the linker defines them as the bounds of the output
/// section of that name. Returns the section name.
pub fn start_stop_target(name: &[u8]) -> Option<&[u8]> {
    let sec = name.strip_prefix(b"__start_").or_else(|| name.strip_prefix(b"__stop_"))?;
    c_identifier(sec)
}

/// `__phys_start_SECNAME` / `__phys_stop_SECNAME`: under
/// `--physical-image-base`, the bounds of that section's load image.
pub fn phys_start_stop_target(name: &[u8]) -> Option<&[u8]> {
    let sec = name.strip_prefix(b"__phys_start_").or_else(|| name.strip_prefix(b"__phys_stop_"))?;
    c_identifier(sec)
}

/// `.startof.SECNAME` / `.sizeof.SECNAME` (GNU ld's `lang_init_startof_sizeof`):
/// the address and size of the output section of any name, defined hidden.
pub fn startof_sizeof_target(name: &[u8]) -> Option<&[u8]> {
    let sec = name.strip_prefix(b".startof.").or_else(|| name.strip_prefix(b".sizeof."))?;
    (!sec.is_empty()).then_some(sec)
}

fn c_identifier(sec: &[u8]) -> Option<&[u8]> {
    let mut bytes = sec.iter();
    let first = bytes.next()?;
    if !(first.is_ascii_alphabetic() || *first == b'_') {
        return None;
    }
    bytes.all(|b| b.is_ascii_alphanumeric() || *b == b'_').then_some(sec)
}

/// The part of a `__start_`/`__stop_` name after the prefix, whatever it is.
pub fn start_stop_suffix(name: &[u8]) -> Option<&[u8]> {
    name.strip_prefix(b"__start_").or_else(|| name.strip_prefix(b"__stop_")).filter(|suffix| !suffix.is_empty())
}

/// Does mold's `--start-stop` spell `section` as `suffix`? It drops one
/// leading dot and writes every byte that is not ASCII alphanumeric as `_`.
pub fn start_stop_spells(section: &[u8], suffix: &[u8]) -> bool {
    let section = section.strip_prefix(b".").unwrap_or(section);
    section.len() == suffix.len()
        && section
            .iter()
            .zip(suffix)
            .all(|(&byte, &spelled)| spelled == if byte.is_ascii_alphanumeric() { byte } else { b'_' })
}

/// Is `name` the IRELATIVE table's bound in the spelling of the other
/// record form? GNU ld and lld define `__rela_iplt_*` where the records
/// are RELA and `__rel_iplt_*` where they are REL, and leave the other
/// undefined, so a weak reference to it reads 0.
pub fn is_other_iplt_bound(name: &[u8], rela: bool) -> bool {
    if rela {
        matches!(name, b"__rel_iplt_start" | b"__rel_iplt_end")
    } else {
        matches!(name, b"__rela_iplt_start" | b"__rela_iplt_end")
    }
}

/// The default-visibility names the linker defines at the image's standard
/// bounds when anything names them, a shared library's definition
/// included (LLD's `addReservedSymbols`; GNU ld's default script). An
/// executable defines its own and exports it, as both linkers do.
pub const STANDARD_LINKER_SYMBOLS: [&[u8]; 8] =
    [b"__bss_start", b"end", b"_end", b"etext", b"_etext", b"__etext", b"edata", b"_edata"];

/// Exact wrap mappings with a conservative name-length rejection filter.
pub struct WrapRenames<'link> {
    names: FxHashMap<&'link [u8], &'link [u8]>,
    lengths: u64,
    max_len: usize,
}

impl<'link> WrapRenames<'link> {
    pub fn new(names: FxHashMap<&'link [u8], &'link [u8]>) -> Self {
        let (lengths, max_len) = names
            .keys()
            .fold((0u64, 0usize), |(bits, max), name| (bits | (1 << (name.len() % 64)), max.max(name.len())));
        Self { names, lengths, max_len }
    }
    pub fn iter(&self) -> impl Iterator<Item = (&&'link [u8], &&'link [u8])> {
        self.names.iter()
    }

    #[inline]
    pub fn get(&self, name: &[u8]) -> Option<&&'link [u8]> {
        if name.len() > self.max_len || self.lengths & (1 << (name.len() % 64)) == 0 {
            return None;
        }
        self.lookup(name)
    }

    /// Out of line, so the length filter above inlines into hot name loops
    /// and the hash lookup does not.
    #[inline(never)]
    fn lookup(&self, name: &[u8]) -> Option<&&'link [u8]> {
        self.names.get(name)
    }

    pub fn remove(&mut self, name: &[u8]) {
        // Stale length bits only admit extra exact lookups.
        self.names.remove(name);
    }

    pub fn is_empty(&self) -> bool {
        self.names.is_empty()
    }
}

/// ld.lld's --wrap also sends a file's references through its own defined
/// `foo` to `__wrap_foo` (GNU ld renames only undefined references, as
/// phase 1 did), while `__real_foo` still names `foo`. Only a wrapper that
/// something defines takes them over.
pub fn redirect_wrapped_definitions(
    files: &[bald_input_types::FileRef<'_>],
    resolution: &mut Resolution<'_>,
    wrap: &[String],
) {
    use rayon::prelude::{IntoParallelRefMutIterator, ParallelIterator};
    let renames: FxHashMap<GlobalId, GlobalId> = (wrap.iter())
        .filter_map(|name| {
            let real = resolution.lookup_idx(name.as_bytes())?;
            let wrapper = resolution.lookup_idx(format!("__wrap_{name}").as_bytes())?;
            (real != wrapper).then_some((real, wrapper))
        })
        .collect();
    if renames.is_empty() {
        return;
    }
    let mut slots: Vec<_> = (files.iter())
        .zip(resolution.file_globals.iter_mut())
        .map(|(file, slots)| (&file.symbols[file.first_global.min(file.symbols.len())..], &mut **slots))
        .collect();
    slots.par_iter_mut().for_each(|(symbols, slots)| {
        for (symbol, slot) in symbols.iter().zip(slots.iter_mut()) {
            if !symbol.is_undef()
                && let Some(&wrapper) = renames.get(slot)
            {
                *slot = wrapper;
            }
        }
    });
}

/// The slots for `Resolution::debug_unwraps`: each reference spelled `foo`
/// that resolves to `__wrap_foo`, where a wrapper replaced it. References
/// spelled `__wrap_foo` or `__real_foo` keep their resolution.
pub fn debug_unwraps(
    files: &[bald_input_types::FileRef<'_>],
    resolution: &Resolution<'_>,
    wrap: &[String],
) -> Vec<DebugUnwrap> {
    use rayon::prelude::{IndexedParallelIterator, IntoParallelRefIterator, ParallelIterator};
    let wrappers: Vec<(GlobalId, &[u8], Option<GlobalId>)> = (wrap.iter())
        .filter_map(|name| {
            let wrapper = resolution.lookup_idx(format!("__wrap_{name}").as_bytes())?;
            let real = resolution.lookup_idx(name.as_bytes());
            (real != Some(wrapper)).then_some((wrapper, name.as_bytes(), real))
        })
        .collect();
    if wrappers.is_empty() {
        return Vec::new();
    }
    (files.par_iter())
        .zip(resolution.file_globals.par_iter())
        .enumerate()
        .flat_map_iter(|(file, (object, slots))| {
            let symbols = &object.symbols[object.first_global.min(object.symbols.len())..];
            let wrappers = &wrappers;
            (symbols.iter().zip(slots.iter()).enumerate()).filter_map(move |(offset, (symbol, slot))| {
                let &(_, _, real) =
                    wrappers.iter().find(|(wrapper, name, _)| wrapper == slot && object.sym_name(symbol) == *name)?;
                Some(DebugUnwrap { file: file as u32, offset: offset as u32, real })
            })
        })
        .collect()
}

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
