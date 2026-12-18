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

/// Only jobs with repeated merge lookups install a memo. On a section
/// change invalidate the keys, leaving the old values behind until reused.
struct PreparedCache<'a> {
    lookup: PreparedFragments<'a>,
    keys: [u64; 32],
    values: [u64; 32],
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
            cache.keys = [0; 32];
        } else {
            self.prepared = Some(PreparedCache { lookup, keys: [0; 32], values: [0; 32] });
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
        if !self.last_sym.is(sym_idx) {
            if sym_idx >= obj.first_global
                && let Some(resolution) = layout.resolution
            {
                return global_section_value(layout, resolution, job, obj, sym_idx, addend);
            }
            let shndx = SectionId::from_u32(obj.sym_shndx(sym_idx));
            if !self.last_shndx.is(shndx) {
                let placement = &layout.placements[job.section.file().index()][shndx.index()];
                let fm = &layout.merge[placement.merge_map().index()];
                let base = layout.outsecs[fm.outsec].addr;
                if PREPARED {
                    self.install(fm.prepare_lookup());
                } else {
                    self.last_map = Some(fm);
                }
                self.last_base = base;
                self.last_shndx.set(shndx);
            }
            self.last_sym_value = obj.symbols[sym_idx].st_value;
            self.last_sym.set(sym_idx);
        }
        let input_offset = self.last_sym_value.wrapping_add(addend as u64);
        let mapped = if PREPARED {
            let prepared = self.prepared.as_mut().expect("missing prepared merge section");
            let slot = input_offset as usize & (prepared.values.len() - 1);
            let cache_key = input_offset.wrapping_add(1);
            if cache_key != 0 && prepared.keys[slot] == cache_key {
                prepared.values[slot]
            } else {
                let mapped =
                    prepared.lookup.map_offset(input_offset).map_err(|e| anyhow::anyhow!("{}: {e}", obj.name))?;
                prepared.values[slot] = mapped;
                prepared.keys[slot] = cache_key;
                mapped
            }
        } else {
            self.last_map
                .expect("missing merge section")
                .map_offset(input_offset)
                .map_err(|e| anyhow::anyhow!("{}: {e}", obj.name))?
        };
        Ok(self.last_base + mapped)
    }
}
