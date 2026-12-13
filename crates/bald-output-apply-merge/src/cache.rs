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

    /// # Safety
    /// `sym_idx` must identify a merge-section symbol in this object's symbol
    /// table, and its placement must name a valid map in this layout.
    /// ```compile_fail,E0133
    /// fn unchecked(state: &mut bald_output_apply_merge::MergeState<'_, '_, '_, true>) {
    ///     let _ = state.resolve(usize::MAX, 0);
    /// }
    /// ```
    #[inline(always)]
    pub unsafe fn resolve(&mut self, sym_idx: usize, addend: i64) -> Result<u64> {
        // SAFETY: the stored context is fixed and the caller validates the symbol.
        unsafe { self.cache.resolve(self.job, self.obj, self.layout, sym_idx, addend) }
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

    /// # Safety
    /// The symbol and its placement must be valid as for [`MergeState::resolve`].
    #[inline(always)]
    pub unsafe fn resolve(&self, sym_idx: usize, addend: i64) -> Result<u64> {
        let state = self.cache.get_or_init(|| std::cell::RefCell::new(Cache::new()));
        // SAFETY: this cache has one fixed context and the caller validates the symbol.
        unsafe { state.borrow_mut().resolve(self.job, self.obj, self.layout, sym_idx, addend) }
    }
}

struct Cache<'a, 'link, const PREPARED: bool> {
    last_shndx: CachedSection,
    last_map: Option<&'a FragMap<'link>>,
    last_base: u64,
    last_sym: CachedSymbol,
    last_sym_value: u64,
    prepared: PreparedCacheSlot<'link>,
}

/// Branch-free storage for the cache installed with `last_map`.
///
/// The relocation loop already branches when its section changes; installing
/// the prepared map in that arm spares every merge relocation an `Option`
/// test. Debug builds keep an initialization witness.
struct PreparedCacheSlot<'link> {
    cache: std::mem::MaybeUninit<PreparedCache<'link>>,
    #[cfg(debug_assertions)]
    initialized: bool,
}

impl<'link> PreparedCacheSlot<'link> {
    #[inline(always)]
    fn empty() -> Self {
        Self {
            cache: std::mem::MaybeUninit::uninit(),
            #[cfg(debug_assertions)]
            initialized: false,
        }
    }

    #[inline(always)]
    fn install(&mut self, bucket: PreparedOffsetMap<'link>) {
        self.cache.write(PreparedCache::new(bucket));
        #[cfg(debug_assertions)]
        {
            self.initialized = true;
        }
    }

    #[inline(always)]
    fn installed_mut(&mut self) -> &mut PreparedCache<'link> {
        #[cfg(debug_assertions)]
        debug_assert!(self.initialized, "prepared merge cache is not installed");
        // SAFETY: the PREPARED relocation specialization installs this slot
        // in the same section-cache miss that publishes `last_map`. Every
        // path reaching prepared lookup has either taken that miss or reused
        // the resulting cached map. Debug builds retain an explicit witness.
        unsafe { self.cache.assume_init_mut() }
    }
}

#[cfg(not(debug_assertions))]
const _: [(); std::mem::size_of::<PreparedCache<'static>>()] = [(); std::mem::size_of::<PreparedCacheSlot<'static>>()];

/// The state installed with a prepared fragment map.
struct PreparedCache<'link> {
    bucket: PreparedOffsetMap<'link>,
    // Merge-heavy debug links repeatedly name the same short working set of
    // string offsets, but almost never twice in a row. Keep a 32-entry direct
    // memo per job. Keys use input_offset + 1, reserving zero for an empty
    // slot, and are cleared only when the merge section changes. Values stay
    // uninitialized until their nonzero key is published.
    keys: [u64; 32],
    cache_values: [std::mem::MaybeUninit<u64>; 32],
}

impl<'link> PreparedCache<'link> {
    #[inline(always)]
    fn new(bucket: PreparedOffsetMap<'link>) -> Self {
        Self { bucket, keys: [0; 32], cache_values: [std::mem::MaybeUninit::uninit(); 32] }
    }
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
            prepared: PreparedCacheSlot::empty(),
        }
    }

    // SAFETY: always use the same job, object and layout for this cache.
    // The symbol and its placement must belong to that context.
    #[inline(always)]
    unsafe fn resolve(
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
        let (fm, base, sym_value) = if PREPARED && self.last_sym.is(sym_idx) {
            debug_assert!(self.last_map.is_some());
            // SAFETY: `last_sym` is installed only together with `last_map`,
            // which points into immutable `layout`.
            (unsafe { self.last_map.unwrap_unchecked() }, self.last_base, self.last_sym_value)
        } else {
            if sym_idx >= obj.first_global
                && let Some(resolution) = layout.resolution
            {
                return global_section_value(layout, resolution, job, obj, sym_idx, addend);
            }
            let shndx = SectionId::from_u32(obj.sym_shndx(sym_idx));
            let cached = if self.last_shndx.is(shndx) {
                debug_assert!(self.last_map.is_some());
                // SAFETY: a matching section index was installed with this
                // map borrowed from immutable `layout`.
                (unsafe { self.last_map.unwrap_unchecked() }, self.last_base)
            } else {
                let placement = &layout.placements[job.section.file().index()][shndx.index()];
                let fm = &layout.merge[placement.merge_map().index()];
                let base = layout.outsecs[fm.outsec].addr;
                self.last_shndx.set(shndx);
                self.last_map = Some(fm);
                self.last_base = base;
                if PREPARED {
                    self.prepared.install(fm.prepare_offset_map());
                }
                (fm, base)
            };
            self.last_sym.set(sym_idx);
            self.last_sym_value = obj.symbols[sym_idx].st_value;
            (cached.0, cached.1, self.last_sym_value)
        };
        let input_offset = sym_value.wrapping_add(addend as u64);
        let mapped = if PREPARED {
            let prepared = self.prepared.installed_mut();
            let slot = input_offset as usize & (prepared.cache_values.len() - 1);
            let cache_key = input_offset.wrapping_add(1);
            if cache_key != 0 && prepared.keys[slot] == cache_key {
                // SAFETY: a nonzero key is published only after its value.
                unsafe { *prepared.cache_values[slot].assume_init_ref() }
            } else {
                let mapped = unsafe { fm.map_offset_prepared(prepared.bucket, input_offset) }
                    .map_err(|e| anyhow::anyhow!("{}: {e}", obj.name))?;
                prepared.cache_values[slot].write(mapped);
                prepared.keys[slot] = cache_key;
                mapped
            }
        } else {
            fm.map_offset(input_offset).map_err(|e| anyhow::anyhow!("{}: {e}", obj.name))?
        };
        Ok(base + mapped)
    }
}
