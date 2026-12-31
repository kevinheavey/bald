#![forbid(unsafe_code)]

use anyhow::Result;

use bald_input_types::{ObjectFile, SectionId, SymbolId, SymbolValue};
use bald_layout_merge_types::{FragMap, OutputSection, PreparedFragments};
use bald_layout_placement::Placement;
use bald_output_apply_types::{Job, RelocationLayout};

#[derive(Clone, Copy)]
pub struct GlobalSections<'a> {
    globals: &'a [bald_resolve_types::Global<'a>],
    files: &'a [&'a mut [bald_input_types::GlobalId]],
}

#[derive(Clone, Copy)]
pub struct MergeLayout<'a, 'link> {
    pub tombstone: Option<u64>,
    pub resolution: Option<GlobalSections<'a>>,
    pub files: &'a [bald_input_types::FileRef<'link>],
    pub placements: &'a [&'link mut [Placement]],
    pub merge: &'a [FragMap<'link>],
    pub outsecs: &'a [OutputSection],
}

impl<'a, 'link> MergeLayout<'a, 'link> {
    pub fn new(
        layout: &RelocationLayout<'a, 'link>,
        job: &Job,
        obj: &ObjectFile<'link>,
        resolution: &'a bald_resolve_types::Resolution<'_>,
    ) -> Self {
        let section = job.section.section();
        let tombstone = if obj.sections[section.index()].sh_flags & bald_elf_types::SHF_ALLOC == 0 {
            bald_output_apply_routing::discarded::tombstone(obj, section, layout.dead_reloc, layout.lld)
        } else {
            None
        };
        Self {
            resolution: Some(GlobalSections { globals: &resolution.globals, files: &resolution.file_globals }),
            files: layout.files,
            tombstone,
            placements: layout.placements,
            merge: layout.merge,
            outsecs: layout.outsecs,
        }
    }
}

/// Load a relocation's value and merge-section marker in the order selected
/// for this job. Inline so `MERGE_FIRST` still produces the two benchmarked
/// loop variants with no runtime branch.
#[inline(always)]
pub fn symbol_value<const MERGE_FIRST: bool>(
    obj: &ObjectFile,
    values: &[SymbolValue],
    symbol_flags: &[u8],
    symbol: SymbolId,
) -> Result<(u64, bool)> {
    let sym_idx = symbol.index();
    let (value, flags) = if MERGE_FIRST {
        let flags = symbol_flags[sym_idx];
        let value =
            if flags & bald_input_types::symbol_flags::MERGE != 0 { SymbolValue::ZERO } else { values[sym_idx] };
        (value, flags)
    } else {
        let value = values[sym_idx];
        (value, symbol_flags[sym_idx])
    };
    let Some(value) = value.get(flags) else {
        return Err(undefined(obj, symbol));
    };
    Ok((value, flags & bald_input_types::symbol_flags::MERGE != 0))
}

#[cold]
fn undefined(obj: &ObjectFile<'_>, symbol: SymbolId) -> anyhow::Error {
    bald_error::resolution(format!(
        "{}: undefined symbol {} (reference survived TLS relaxation)",
        obj.name,
        String::from_utf8_lossy(obj.sym_name(&obj.symbols[symbol.index()]))
    ))
}

/// Reusable stack space. Binding installs a fresh cache, even when two
/// layouts have the same lifetime and identical symbol ordinals. Keep this
/// separate from the resolver so the context can stay in registers.
pub struct MergeSlot<'a, 'link, const PREPARED: bool> {
    cache: std::mem::MaybeUninit<Cache<'a, 'link, PREPARED>>,
}

impl<'a, 'link, const PREPARED: bool> MergeSlot<'a, 'link, PREPARED> {
    #[inline(always)]
    pub const fn empty() -> Self {
        Self { cache: std::mem::MaybeUninit::uninit() }
    }

    #[inline(always)]
    pub fn bind(
        &mut self,
        job: &'a Job,
        obj: &'a ObjectFile<'link>,
        layout: &'a MergeLayout<'a, 'link>,
    ) -> MergeState<'_, 'a, 'link, PREPARED> {
        MergeState { job, obj, layout, cache: self.cache.write(Cache::new()) }
    }
}

/// A scoped merge resolver. Its cache and map references cannot be used with
/// another job, object, or layout, even with identical lifetimes.
///
/// Lookup mode belongs to the cache, so an ordinary lookup cannot publish a
/// map reference that a later prepared lookup mistakes for an installed radix.
/// ```compile_fail,E0308
/// use bald_output_apply_merge::MergeState;
/// fn change_mode(state: &mut MergeState<'_, '_, '_, false>) {
///     let _: &mut MergeState<'_, '_, '_, true> = state;
/// }
/// ```
/// A cache also cannot escape a temporary layout, even when the input bytes
/// themselves live longer:
/// ```compile_fail,E0515
/// use bald_input_types::ObjectFile;
/// use bald_output_apply_merge::{MergeLayout, MergeSlot, MergeState};
/// use bald_output_apply_types::Job;
/// fn escape<'a, 'link>(slot: &'a mut MergeSlot<'a, 'link, true>, job: &'a Job, obj: &'a ObjectFile<'link>,
///                     layout: &'a MergeLayout<'a, 'link>) -> MergeState<'a, 'a, 'link, true> {
///     let maps = Vec::new();
///     let temporary = MergeLayout { merge: &maps, ..*layout };
///     slot.bind(job, obj, &temporary)
/// }
/// ```
#[cfg_attr(doctest, doc = include_str!("../tests/context_lifetimes.md"))]
pub struct MergeState<'cache, 'a, 'link, const PREPARED: bool> {
    job: &'a Job,
    obj: &'a ObjectFile<'link>,
    layout: &'a MergeLayout<'a, 'link>,
    cache: &'cache mut Cache<'a, 'link, PREPARED>,
}

impl<'cache, 'a, 'link, const PREPARED: bool> MergeState<'cache, 'a, 'link, PREPARED> {
    #[inline(always)]
    pub fn cached_symbol(&self, sym_idx: usize) -> bool {
        self.cache.cached_symbol(sym_idx)
    }

    #[inline]
    fn local_map(&self, sym: usize) -> Option<&'a FragMap<'link>> {
        if !PREPARED || sym >= self.obj.first_global {
            return None;
        }
        let section = self.obj.sym_shndx(sym) as usize;
        let file = self.job.section.file().index();
        let id = self.layout.placements[file].get(section)?.checked_merge_map()?;
        self.layout.merge.get(id.index())
    }

    /// Visit the addend and resolved address of each string in a local
    /// merge section. An unavailable table leaves the entire run to lookup.
    pub fn visit_local_strings(&self, sym: usize, mut visit: impl FnMut(i64, u64) -> bool) {
        let Some(map) = self.local_map(sym) else { return };
        let Some(table) = map.string_table() else { return };
        let base = self.layout.outsecs[map.outsec.index()].addr;
        let value = self.obj.symbols[sym].st_value;
        table.visit(&mut |off, out| {
            let addend = u64::from(off).wrapping_sub(value) as i64;
            base.checked_add(u64::from(out)).is_some_and(|address| visit(addend, address))
        });
    }

    /// Bind one run of addends to a local merge symbol. A miss leaves
    /// diagnostics and global symbol resolution to the ordinary path.
    #[inline]
    pub fn local_offsets(&mut self, sym: usize, first: i64) -> Option<impl FnMut(i64) -> Option<u64> + '_> {
        let map = self.local_map(sym)?;
        if !self.cached_symbol(sym) {
            self.resolve(sym, first).ok()?;
        }
        let prepared = self.cache.prepared.as_mut()?;
        let base = self.cache.last_base;
        let value = self.cache.last_sym_value;
        // DWARF references usually hit a string start. Check that before
        // consulting the memo for repeats and interior offsets.
        let strings = map.string_table().map(|table| table.index());
        Some(
            #[inline(always)]
            move |addend| {
                let at = value.wrapping_add_signed(addend);
                base.checked_add(strings.and_then(|table| table.try_start(at)).or_else(|| prepared.offset(at).ok())?)
            },
        )
    }

    /// Resolve a section symbol using this job's merge placement and layout.
    #[inline(always)]
    pub fn resolve(&mut self, sym_idx: usize, addend: i64) -> Result<u64> {
        self.cache.resolve(self.job, self.obj, self.layout, sym_idx, addend)
    }
}

/// RISC-V passes an immutable callback to the applier. Keep the cache lazy,
/// independent of the references captured by the callback.
pub struct LazyMerge<'a, 'link> {
    job: &'a Job,
    obj: &'a ObjectFile<'link>,
    layout: &'a MergeLayout<'a, 'link>,
    cache: std::cell::OnceCell<std::cell::RefCell<Cache<'a, 'link, false>>>,
}

impl<'a, 'link> LazyMerge<'a, 'link> {
    #[inline(always)]
    pub fn new(job: &'a Job, obj: &'a ObjectFile<'link>, layout: &'a MergeLayout<'a, 'link>) -> Self {
        Self { job, obj, layout, cache: std::cell::OnceCell::new() }
    }

    /// Resolve a section symbol as for [`MergeState::resolve`].
    #[inline(always)]
    pub fn resolve(&self, sym_idx: usize, addend: i64) -> Result<u64> {
        let state = self.cache.get_or_init(|| std::cell::RefCell::new(Cache::new()));
        state.borrow_mut().resolve(self.job, self.obj, self.layout, sym_idx, addend)
    }
}

struct Cache<'a, 'link, const PREPARED: bool> {
    last_shndx: CachedSection,
    last_map: Option<&'a FragMap<'link>>,
    last_base: u64,
    last_sym: CachedSymbol,
    last_sym_value: u64,
    prepared: Option<PreparedCache<'a>>,
}

/// Entries of the memo. A power of two.
const SLOTS: usize = 32;

/// Only jobs with repeated merge lookups install a memo. On a section
/// change invalidate the keys, leaving the old values behind until reused.
struct PreparedCache<'a> {
    lookup: PreparedFragments<'a>,
    keys: [u64; SLOTS],
    values: [u64; SLOTS],
}

/// One-word cache tags whose empty sentinel can never be taken for a real
/// section or symbol index.
#[repr(transparent)]
struct CachedSection(u32);

impl CachedSection {
    const EMPTY: Self = Self(u32::MAX);

    #[inline(always)]
    fn is(&self, section: SectionId) -> bool {
        self.0 == section.get()
    }

    #[inline(always)]
    fn set(&mut self, section: SectionId) {
        debug_assert_ne!(section.get(), u32::MAX);
        self.0 = section.get();
    }
}

#[repr(transparent)]
struct CachedSymbol(usize);

impl CachedSymbol {
    const EMPTY: Self = Self(usize::MAX);

    #[inline(always)]
    fn is(&self, symbol: usize) -> bool {
        self.0 == symbol
    }

    #[inline(always)]
    fn set(&mut self, symbol: usize) {
        debug_assert_ne!(symbol, usize::MAX);
        self.0 = symbol;
    }
}

impl<'a, 'link, const PREPARED: bool> Cache<'a, 'link, PREPARED> {
    /// A symbol already resolved through this context's prepared merge map.
    /// Its merge marker is immutable, even when the next addend differs.
    #[inline(always)]
    fn cached_symbol(&self, sym_idx: usize) -> bool {
        PREPARED && self.last_sym.is(sym_idx)
    }

    #[inline(always)]
    fn new() -> Self {
        Self {
            last_shndx: CachedSection::EMPTY,
            last_map: None,
            last_base: 0,
            last_sym: CachedSymbol::EMPTY,
            last_sym_value: 0,
            prepared: None,
        }
    }

    #[inline(always)]
    fn install(&mut self, lookup: PreparedFragments<'a>) {
        if let Some(cache) = &mut self.prepared {
            cache.lookup = lookup;
            cache.keys = [0; SLOTS];
        } else {
            self.prepared = Some(PreparedCache { lookup, keys: [0; SLOTS], values: [0; SLOTS] });
        }
    }

    #[inline(always)]
    fn resolve(
        &mut self,
        job: &'a Job,
        obj: &'a ObjectFile<'link>,
        layout: &'a MergeLayout<'a, 'link>,
        sym_idx: usize,
        addend: i64,
    ) -> Result<u64> {
        // Merge references in one section overwhelmingly target the same
        // merge section (e.g. .debug_str), so cache the last FragMap and its
        // output-section base instead of re-hashing `(file, shndx)` and
        // reloading the base address on every one. Cache the section symbol's
        // value with them: repeated references avoid the ELF symbol table.
        if self.last_sym.is(sym_idx) {
            return self.offset(obj, addend);
        }
        self.enter(job, obj, layout, sym_idx, addend)
    }

    /// Resolve a symbol that is not the last one, and remember it.
    #[inline(never)]
    fn enter(
        &mut self,
        job: &'a Job,
        obj: &'a ObjectFile<'link>,
        layout: &'a MergeLayout<'a, 'link>,
        sym_idx: usize,
        addend: i64,
    ) -> Result<u64> {
        if sym_idx >= obj.first_global
            && let Some(resolution) = layout.resolution
        {
            return global_section_value(layout, resolution, job, obj, sym_idx, addend);
        }
        let shndx = SectionId::from_u32(obj.sym_shndx(sym_idx));
        if self.last_shndx.is(shndx) {
            self.last_sym_value = obj.symbols[sym_idx].st_value;
            self.last_sym.set(sym_idx);
            return self.offset(obj, addend);
        }
        let placement = &layout.placements[job.section.file().index()][shndx.index()];
        let fm = &layout.merge[placement.merge_map().index()];
        self.last_base = layout.outsecs[fm.outsec.index()].addr;
        self.last_shndx.set(shndx);
        self.last_sym_value = obj.symbols[sym_idx].st_value;
        self.last_sym.set(sym_idx);
        if PREPARED {
            self.install(fm.prepare_lookup());
            return self.offset(obj, addend);
        }
        self.last_map = Some(fm);
        self.offset(obj, addend)
    }

    /// The output address of an addend to the last symbol.
    #[inline(always)]
    fn offset(&mut self, obj: &'a ObjectFile<'link>, addend: i64) -> Result<u64> {
        let input_offset = self.last_sym_value.wrapping_add(addend as u64);
        let base = self.last_base;
        let mapped = if PREPARED {
            let Some(prepared) = &mut self.prepared else { panic!("missing prepared merge section") };
            prepared.offset(input_offset)
        } else {
            let Some(map) = self.last_map else { panic!("missing merge section") };
            map.map_offset(input_offset)
        };
        match mapped {
            Ok(mapped) => Ok(base + mapped),
            Err(error) => Err(located(obj, error)),
        }
    }
}

impl PreparedCache<'_> {
    #[inline(always)]
    fn offset(&mut self, input_offset: u64) -> Result<u64> {
        let slot = input_offset as usize & (SLOTS - 1);
        let cache_key = input_offset.wrapping_add(1);
        if cache_key != 0 && self.keys[slot] == cache_key {
            return Ok(self.values[slot]);
        }
        let mapped = self.lookup.map_offset(input_offset)?;
        self.values[slot] = mapped;
        self.keys[slot] = cache_key;
        Ok(mapped)
    }
}

#[cold]
fn located(obj: &ObjectFile<'_>, error: anyhow::Error) -> anyhow::Error {
    anyhow::anyhow!("{}: {error}", obj.name)
}

/// Resolve global section identity through the selected definition before S+A mapping.
#[cold]
fn global_section_value(
    layout: &MergeLayout<'_, '_>,
    resolution: GlobalSections<'_>,
    job: &Job,
    obj: &ObjectFile<'_>,
    sym: usize,
    addend: i64,
) -> Result<u64> {
    let global = resolution.files[job.section.file().index()][sym - obj.first_global];
    let bald_resolve_types::Definition::Section(reference) = resolution.globals[global.index()].def else {
        anyhow::bail!("merge section symbol has no selected definition");
    };
    let target = layout.files[reference.file.index()];
    let section = target
        .sym_real_section(reference.sym.index())
        .ok_or_else(|| anyhow::anyhow!("merge section symbol has no input section"))?;
    let placement = &layout.placements[reference.file.index()][section.index()];
    let map = placement
        .checked_merge_map()
        .and_then(|id| layout.merge.get(id.index()))
        .ok_or_else(|| anyhow::anyhow!("merge symbol has no valid fragment map"))?;
    let offset = target.symbols[reference.sym.index()].st_value.wrapping_add(addend as u64);
    map.map_addr(layout.outsecs, offset)
}

/// Resolve PPC64's merge references.
#[inline]
pub fn merge_value(
    job: &Job,
    obj: &ObjectFile<'_>,
    layout: &RelocationLayout<'_, '_>,
    symbol: SymbolId,
    addend: i64,
) -> Result<u64> {
    let file = job.section.file().index();
    let symbol = symbol.index();
    let shndx = obj.sym_shndx(symbol) as usize;
    let placement = &layout.placements[file][shndx];
    let map = placement
        .checked_merge_map()
        .and_then(|id| layout.merge.get(id.index()))
        .ok_or_else(|| anyhow::anyhow!("merge symbol has no valid fragment map"))?;
    let base = layout.outsecs[map.outsec].addr;
    let offset = obj.symbols[symbol].st_value.wrapping_add_signed(addend);
    match map.map_offset(offset) {
        Ok(mapped) => Ok(base.wrapping_add(mapped)),
        Err(error) => Err(anyhow::anyhow!("{}: {error}", obj.name)),
    }
}
