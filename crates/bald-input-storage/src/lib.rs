mod native_names;
use anyhow::Result;
use bald_arena_core::{
    AlignArena, ArenaDrop, DropHead, Mapping, StorageOwner, arena_array_size, checked_arena_add, validate_arena_size,
};
use bald_input_policy::ParsePolicy;
use std::mem::{MaybeUninit, align_of, needs_drop, size_of};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
/// One link's storage owner, and the parse policy of that link's inputs.
#[derive(Clone, Default)]
pub struct LinkStorage {
    owner: StorageOwner,
    parse: Arc<ParsePolicy>,
}
impl LinkStorage {
    pub fn new() -> Self {
        Self::owned_by(StorageOwner::new())
    }
    pub fn new_one_shot() -> Self {
        Self::owned_by(StorageOwner::new_one_shot())
    }
    fn owned_by(owner: StorageOwner) -> Self {
        Self { owner, parse: Arc::default() }
    }
    pub fn with_arena_counter(self, counter: Arc<bald_arena_counter::ArenaCounter>) -> Self {
        Self { owner: self.owner.with_arena_counter(counter), parse: self.parse }
    }
    /// Before parse, select section GC's name checks and lazy debug decompression.
    pub fn set_section_policy(&self, gc_names: bool, defer_debug: bool) {
        self.parse.gc_names.store(gc_names, Ordering::Relaxed);
        self.parse.defer_debug.store(defer_debug, Ordering::Relaxed);
    }
    /// Applies to eager expansion only. Later extractions must finish their own decoding.
    pub fn set_overlap_debug(&self, enable: bool) {
        self.parse.overlap_debug.store(enable, Ordering::Relaxed);
    }
    pub fn overlap_debug(&self) -> bool {
        self.parse.overlap_debug.load(Ordering::Relaxed)
    }
    pub fn defer_debug(&self) -> bool {
        self.parse.defer_debug.load(Ordering::Relaxed)
    }
    #[inline]
    /// Classify each defined global's name at parse; see `ParsePolicy::name_classes`.
    pub fn classify_names(&self, classifier: Box<bald_input_policy::NameClass>) {
        let _ = self.parse.name_classes.set(bald_input_policy::NameClassifier(classifier));
    }
    pub fn name_classifier(&self) -> Option<&bald_input_policy::NameClassifier> {
        self.parse.name_classes.get().filter(|_| !self.parse.stale_name_classes.load(Ordering::Relaxed))
    }
    pub fn invalidate_name_classes(&self) {
        self.parse.stale_name_classes.store(true, Ordering::Relaxed);
    }
    /// Only look up per-object codes if parsing could have produced them
    /// under the current version script.
    pub fn name_classes_current(&self) -> bool {
        self.name_classifier().is_some()
    }
    /// Hint each named section's placement at parse, passing the stored
    /// keep-text-prefix mode to its stateless callback; see `ParsePolicy::section_hints`.
    pub fn hint_sections(&self, keep_text_prefix: bool, hinter: bald_input_policy::SectionHinter) {
        let _ = self.parse.section_hints.set((keep_text_prefix, hinter));
    }
    pub fn section_hinter(&self) -> Option<&(bool, bald_input_policy::SectionHinter)> {
        self.parse.section_hints.get()
    }
    /// The archive-name keys extraction hands to resolution, which
    /// `bald_resolve_name_keys` reads and writes.
    pub fn with_name_keys<R>(&self, f: impl FnOnce(&mut bald_input_policy::NameKeys) -> R + Send) -> R {
        self.parse.name_keys.with(f)
    }
    pub fn name_tables(&self) -> &bald_input_policy::Published {
        &self.parse.name_tables
    }
    pub fn gc_names_enabled(&self) -> bool {
        self.parse.gc_names.load(Ordering::Relaxed)
    }
    /// Set before parsing inputs, including LTO-generated machine objects.
    pub fn validate_lld_inputs(&self, enabled: bool) {
        self.parse.lld.store(enabled, Ordering::Relaxed);
    }
    #[inline]
    pub fn lld_input_validation(&self) -> bool {
        self.parse.lld.load(Ordering::Relaxed)
    }
    /// Only unclaimed GCC IR preserved by a GNU relocatable link may lack machine code.
    pub fn set_relocatable_output(&self, enabled: bool) {
        self.parse.relocatable_output.store(enabled, Ordering::Relaxed);
    }
    pub fn relocatable_output(&self) -> bool {
        self.parse.relocatable_output.load(Ordering::Relaxed)
    }
    pub fn allow_relocatable_lto(&self) {
        self.parse.relocatable_lto.store(true, Ordering::Relaxed);
    }
    pub fn relocatable_lto_allowed(&self) -> bool {
        self.parse.relocatable_lto.load(Ordering::Relaxed)
    }
    pub fn note_dependent_libraries(&self) {
        self.parse.dependent_libraries.store(true, Ordering::Relaxed);
    }
    pub fn has_dependent_libraries(&self) -> bool {
        self.parse.dependent_libraries.load(Ordering::Relaxed)
    }
    pub fn note_gcc_offload(&self) {
        if !self.has_gcc_offload() {
            self.parse.gcc_offload.store(true, Ordering::Relaxed);
        }
    }
    pub fn has_gcc_offload(&self) -> bool {
        self.parse.gcc_offload.load(Ordering::Relaxed)
    }
    pub fn note_ifunc_definition(&self) {
        if !self.has_ifunc_definitions() {
            self.parse.ifunc_definitions.store(true, Ordering::Relaxed);
        }
    }
    /// Notes whether these globals define an ifunc, whose IRELATIVE order
    /// needs lld's insertion ranks (clanker-docs/output-order-policy.md).
    pub fn note_ifunc_definitions(&self, globals: &[bald_elf_abi::Sym]) {
        let ifunc = |sym: &bald_elf_abi::Sym| sym.st_info & 0xf == bald_elf_types::STT_GNU_IFUNC && sym.st_shndx != 0;
        if !self.has_ifunc_definitions() && globals.iter().any(ifunc) {
            self.note_ifunc_definition();
        }
    }
    pub fn has_ifunc_definitions(&self) -> bool {
        self.parse.ifunc_definitions.load(Ordering::Relaxed)
    }
}
impl std::ops::Deref for LinkStorage {
    type Target = StorageOwner;
    fn deref(&self) -> &Self::Target {
        &self.owner
    }
}
const COMPACT_ARENA_BLOCK: usize = 256 * 1024;
const COMPACT_ARENA_REGION: usize = 64 * 1024 * 1024;
/// Owned first blocks that a worker pool can install from its start handler.
/// Each slot is claimed once, so even repeated or concurrent index requests
/// cannot expose the same storage to two thread-local arenas.
pub struct CompactArenaSeed {
    storage: LinkStorage,
    base: usize,
    block_bytes: usize,
    slots: Vec<(AtomicBool, usize)>,
}
impl CompactArenaSeed {
    pub fn reserve(storage: LinkStorage, workers: usize) -> Option<Self> {
        Self::reserve_with_block::<COMPACT_ARENA_BLOCK>(storage, workers)
    }
    /// Seed workers with the same configurable first-block size supported by
    /// `CompactArena::install_current_pool_with_block`.
    pub fn reserve_with_block<const BLOCK_BYTES: usize>(storage: LinkStorage, workers: usize) -> Option<Self> {
        let (workers, bytes) = compact_arena_size(workers, BLOCK_BYTES)?;
        let (base, heads) = map_compact_arena(&storage, bytes, workers)?;
        // Mapping owns the drop heads and storage retains the mapping. Save addresses
        // so the 'static start handler can move without borrowing LinkStorage.
        let slots = heads.iter().map(|head| (AtomicBool::new(false), head as *const DropHead as usize)).collect();
        Some(Self { storage, base, block_bytes: BLOCK_BYTES, slots })
    }
    /// The retained anonymous range, for nondestructive OS page advice.
    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    pub fn mapping_range(&self) -> (*mut u8, usize) {
        (self.base as *mut u8, self.slots.len() * self.block_bytes)
    }
    pub fn install_worker(&self, index: usize) {
        let Some((claimed, head)) = self.slots.get(index) else {
            return;
        };
        if claimed.swap(true, Ordering::AcqRel) {
            return;
        }
        ALIGN_ARENA.with(|arena| {
            // SAFETY: the atomic claim grants this slot to only one call.
            // Distinct slots do not overlap, and storage owns both the zeroed
            // mapping and its drop heads until all link borrows have ended.
            // install_compact_block preserves an already active local arena.
            unsafe {
                let block =
                    std::slice::from_raw_parts_mut((self.base + index * self.block_bytes) as *mut u8, self.block_bytes);
                arena.install_compact_block(&self.storage, block, &*(*head as *const DropHead));
            }
        });
    }
}
/// Link-owned reservation for a wide expansion pool's compact first blocks.
pub struct CompactArena<'link> {
    base: usize,
    bytes: usize,
    block_bytes: usize,
    drop_heads: &'link [DropHead],
    _storage: &'link LinkStorage,
}
impl<'link> CompactArena<'link> {
    /// Reserve the compact region and seed every worker in the current Rayon
    /// pool with one disjoint, zero-filled first block.
    pub fn install_current_pool(par: &bald_par::Par, storage: &'link LinkStorage) -> Option<Self> {
        Self::install_current_pool_with_block::<COMPACT_ARENA_BLOCK>(par, storage)
    }
    /// As [`Self::install_current_pool`], with a caller-selected block size.
    /// The block must be nonzero, eight-byte aligned, and no larger than the
    /// compact reservation limit.
    pub fn install_current_pool_with_block<const BLOCK_BYTES: usize>(
        par: &bald_par::Par,
        storage: &'link LinkStorage,
    ) -> Option<Self> {
        let (workers, bytes) = compact_arena_size(rayon::current_num_threads(), BLOCK_BYTES)?;
        let (base, drop_heads) = map_compact_arena(storage, bytes, workers)?;
        let arena = Self { base, bytes, block_bytes: BLOCK_BYTES, drop_heads, _storage: storage };
        par.broadcast_current(|_, context| {
            if let Some(block) = arena.block(context.index()) {
                ALIGN_ARENA.with(|local| {
                    // SAFETY: each Rayon worker installs its own aligned, zeroed
                    // block and drop head, both retained by this storage owner.
                    unsafe { local.install_compact_block(storage, block, &arena.drop_heads[context.index()]) }
                });
            }
        });
        Some(arena)
    }
    fn block(&self, worker: usize) -> Option<&'link mut [u8]> {
        let offset = worker.checked_mul(self.block_bytes)?;
        offset.checked_add(self.block_bytes).filter(|&end| end <= self.bytes)?;
        // SAFETY: Rayon gives every worker a unique stable index, so each gets
        // one disjoint block inside the retained anonymous mapping. Fresh pages
        // satisfy the zero-fill invariant and the stride preserves alignment.
        unsafe { Some(std::slice::from_raw_parts_mut((self.base + offset) as *mut u8, self.block_bytes)) }
    }
}
fn compact_arena_size(workers: usize, block_bytes: usize) -> Option<(usize, usize)> {
    if block_bytes == 0 || !block_bytes.is_multiple_of(8) || block_bytes > COMPACT_ARENA_REGION {
        return None;
    }
    let workers = workers.min(COMPACT_ARENA_REGION / block_bytes);
    (workers != 0).then(|| (workers, workers * block_bytes))
}
fn map_compact_arena(storage: &LinkStorage, bytes: usize, workers: usize) -> Option<(usize, &[DropHead])> {
    let mapping = storage.retain_mapping(Mapping::anonymous(bytes, workers)?);
    Some((mapping.address() as usize, mapping.drop_heads()))
}

thread_local! {
    static ALIGN_ARENA: AlignArena = const { AlignArena::new() };
}

/// Thread-scoped access to one link's monotonic allocation arena.
#[cfg_attr(doctest, doc = include_str!("../tests/arena_contracts.md"))]
pub struct LinkArena<'arena, 'link> {
    state: &'arena AlignArena,
    storage: &'link LinkStorage,
}

impl LinkStorage {
    /// Run `f` with this thread's arena capability for the current link.
    #[inline(always)]
    pub fn with_arena<'link, R>(&'link self, f: impl for<'arena> FnOnce(&mut LinkArena<'arena, 'link>) -> R) -> R {
        ALIGN_ARENA.with(|state| {
            let mut arena = LinkArena { state, storage: self };
            f(&mut arena)
        })
    }
}

/// One allocation each, as `with_arena` makes it. Aeneas cannot translate a
/// closure over the arena, so code with a proof calls these.
impl LinkStorage {
    #[inline(always)]
    pub fn slice<T: Copy>(&self, len: usize, fill: T) -> &mut [T] {
        self.with_arena(|arena| arena.slice(len, fill))
    }
    #[inline(always)]
    pub fn slice_uninit<T>(&self, len: usize) -> &mut [std::mem::MaybeUninit<T>] {
        self.with_arena(|arena| arena.slice_uninit(len))
    }
    /// Zeros for the relocation tables of an object. This is apart from `slice`,
    /// because code that several crates share is not inlined.
    #[inline(always)]
    pub fn relocation_slots(&self, len: usize) -> &mut [u32] {
        self.with_arena(|arena| arena.slice(len, 0u32))
    }
    #[inline(always)]
    pub fn slice_zeroed<T: bytemuck::Zeroable>(&self, len: usize) -> &mut [T] {
        self.with_arena(|arena| arena.slice_zeroed(len))
    }
    #[inline(always)]
    pub fn slice_sparse_prefault<T: bytemuck::Zeroable>(&self, len: usize) -> &mut [T] {
        self.with_arena(|arena| arena.slice_sparse_prefault(len))
    }
    #[inline(always)]
    pub fn copy_slice<T: Copy>(&self, source: &[T]) -> &mut [T] {
        self.with_arena(|arena| arena.copy_slice(source))
    }
    #[inline(always)]
    pub fn aligned_copy(&self, data: &[u8]) -> &[u8] {
        self.with_arena(|arena| arena.aligned_copy(data))
    }
    #[inline(always)]
    pub fn boxed_no_drop<'link, T: Send + 'link>(&'link self, value: T) -> &'link mut T {
        self.with_arena(|arena| arena.boxed_no_drop(value))
    }
    #[inline(always)]
    pub fn boxed<T: Copy + Send + 'static>(&self, value: T) -> &T {
        self.with_arena(|arena| &*arena.boxed(value))
    }
    /// The values that `make` returns for `0..count`, or its first error.
    /// `make` can use the arena.
    #[inline(always)]
    pub fn try_fill<T: Copy, E>(&self, count: usize, mut make: impl FnMut(usize) -> Result<T, E>) -> Result<&[T], E> {
        if count == 0 {
            return Ok(&[]);
        }
        let slots = self.with_arena(|arena| arena.slice_uninit(count));
        for (index, slot) in slots.iter_mut().enumerate() {
            slot.write(make(index)?);
        }
        // SAFETY: the loop above wrote every slot or returned.
        Ok(unsafe { slots.assume_init_ref() })
    }
}

/// A whole thread-local allocation with temporary borrows until it is consumed.
pub struct ArenaBuffer<'arena, 'link> {
    state: &'arena AlignArena,
    storage: &'link LinkStorage,
    block: usize,
    // A reference here would protect the old slice across a call that
    // grows it through the block pointer. Borrow only while accessing it.
    bytes: std::ptr::NonNull<[u8]>,
    // Length of the largest prefix exposed to a writer. The rest stays zero.
    dirtied: usize,
}

impl<'link> ArenaBuffer<'_, 'link> {
    #[inline]
    pub fn len(&self) -> usize {
        self.bytes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    #[inline]
    pub fn bytes(&mut self) -> &mut [u8] {
        self.prefix(self.len()).unwrap()
    }

    /// Expose only the requested prefix so finishing can leave the unused suffix untouched.
    #[inline]
    pub fn prefix(&mut self, len: usize) -> Option<&mut [u8]> {
        // SAFETY: this buffer owns the entire live allocation exclusively.
        let bytes = unsafe { self.bytes.as_mut() }.get_mut(..len)?;
        self.dirtied = self.dirtied.max(len);
        Some(bytes)
    }

    #[inline]
    pub fn into_bytes(mut self) -> &'link mut [u8] {
        // SAFETY: the link owns these bytes for 'link. Consuming the buffer
        // prevents any further resize or access through its pointer.
        unsafe { self.bytes.as_mut() }
    }

    /// Grow in place only if still the last allocation in this link and block.
    #[inline]
    pub fn grow(&mut self, len: usize) -> bool {
        if !self.state.owns(self.storage) || self.block != self.state.block_id() {
            return false;
        }
        // SAFETY: constructors retain the complete allocation and exclusive
        // access to self rules out tail borrows. The arena checks the bump end.
        let Some(grown) = (unsafe { self.state.grow_last(self.bytes, len) }) else {
            return false;
        };
        self.bytes = grown;
        true
    }

    // Only after a fresh read or a successful latest-allocation check.
    #[inline]
    fn shrink(mut self, used: usize, dirtied: usize) -> Self {
        // SAFETY: the complete allocation is still latest. No writer
        // touched bytes past dirtied and the returned prefix is exclusive.
        let bytes = unsafe { self.state.shrink_last(self.bytes(), used, dirtied) };
        self.bytes = bytes.into();
        self.dirtied = used;
        self
    }

    /// Yield the prefix even when a nested allocation prevents reclamation.
    pub fn finish(mut self, used: usize) -> &'link [u8] {
        let size = self.bytes.len();
        if used == size || !self.grow(size) {
            return &self.into_bytes()[..used];
        }
        let dirtied = used.max(self.dirtied);
        self.shrink(used, dirtied).into_bytes()
    }
}

enum Prefault<'a> {
    None,
    Serial,
    Parallel(&'a bald_par::Par),
}

fn touch_pages(bytes: &mut [u8]) {
    for page in bytes.chunks_mut(4096) {
        page[0] = 0;
        // Keep the store, which faults in a private page, though the byte is
        // already zero.
        std::hint::black_box(&mut page[0]);
    }
}

impl<'arena, 'link> LinkArena<'arena, 'link> {
    #[inline(always)]
    pub fn alloc(&mut self, len: usize) -> &'link mut [u8] {
        self.state.alloc(self.storage, len)
    }

    /// `alloc`, for a buffer filled at once; see `AlignArena::alloc_filled`.
    #[inline(always)]
    pub fn alloc_filled(&mut self, len: usize) -> &'link mut [u8] {
        self.state.alloc_filled(self.storage, len)
    }

    /// Allocate an input image whose unused suffix can be reclaimed.
    pub fn image(&mut self, size: usize) -> ArenaBuffer<'arena, 'link> {
        self.buffer(size, true)
    }

    #[inline]
    fn buffer(&mut self, size: usize, filled: bool) -> ArenaBuffer<'arena, 'link> {
        let bytes = if filled { self.alloc_filled(size) } else { self.alloc(size) };
        let state = self.state;
        ArenaBuffer { state, storage: self.storage, block: state.block_id(), bytes: bytes.into(), dirtied: 0 }
    }

    /// Read a file directly into a fresh allocation. Only this constructor
    /// knows that the bytes beyond a short read are still zero.
    #[inline]
    pub fn read_buffer(
        &mut self,
        file: &std::fs::File,
        size: usize,
        expected: Option<usize>,
    ) -> std::io::Result<ArenaBuffer<'arena, 'link>> {
        let mut buf = self.buffer(size, false);
        let n = bald_input_io::read_expecting(file, buf.bytes(), expected)?;
        Ok(if n == size { buf } else { buf.shrink(n, n) })
    }

    /// Copy bytes into a link-owned 8-byte-aligned buffer. Used for archive members,
    /// which the ar format only aligns to 2 bytes.
    #[inline(always)]
    pub fn aligned_copy(&mut self, data: &[u8]) -> &'link [u8] {
        validate_arena_size(data.len());
        let buf = self.state.alloc(self.storage, data.len());
        buf.copy_from_slice(data);
        &*buf
    }

    /// Copy into the existing arena, advising pages funded by a dense input stream.
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    pub fn aligned_copy_dense(&mut self, data: &[u8], budget: &std::sync::atomic::AtomicUsize) -> &'link [u8] {
        let buf = self.state.alloc_dense(self.storage, data.len(), budget);
        buf.copy_from_slice(data);
        buf
    }

    /// Move a value into the arena and return a link-lifetime reference to it.
    /// Values must be `Send`: the last storage owner may drop on another thread.
    /// ```compile_fail,E0277
    /// use bald_input_storage::LinkStorage;
    /// let storage = LinkStorage::new();
    /// let local = std::rc::Rc::new(());
    /// storage.with_arena(|arena| { arena.boxed(local); });
    /// std::thread::spawn(move || drop(storage)).join().unwrap();
    /// ```
    #[cfg_attr(doctest, doc = include_str!("../tests/retained_lifetime.txt"))]
    #[inline(always)]
    pub fn boxed<T: Send + 'static>(&mut self, val: T) -> &'link mut T {
        // SAFETY: an owned 'static value cannot borrow expired stack data.
        unsafe { self.boxed_borrowed(val) }
    }

    /// Initialize one borrowed record without registering a destructor.
    #[inline(always)]
    pub fn boxed_no_drop<T: Send + 'link>(&mut self, value: T) -> &'link mut T {
        const { assert!(!needs_drop::<T>()) }
        self.slice_uninit::<T>(1)[0].write(value)
    }

    /// Move a value with link-owned borrows into the arena.
    /// # Safety
    /// Borrowed data accessed by T's destructor must remain live until the
    /// storage's final clone is destroyed, regardless of the returned borrow.
    #[inline(always)]
    pub unsafe fn boxed_borrowed<T: Send + 'link>(&mut self, val: T) -> &'link mut T {
        const {
            assert!(align_of::<T>() <= 8, "LinkArena::boxed: alignment above 8 unsupported");
        }
        let record_size =
            if std::mem::needs_drop::<T>() { size_of::<ArenaDrop>().next_multiple_of(align_of::<T>()) } else { 0 };
        let bytes = self.state.alloc(self.storage, checked_arena_add(record_size, size_of::<T>()));
        // SAFETY: fresh, exclusive, suitably aligned arena memory; the value
        // is moved in before the reference is formed. Drop-bearing values
        // carry an intrusive record in the same bump allocation, so reusable
        // callers release nested Vec/map allocations without a malloc here.
        unsafe {
            // Derive both pointers from one borrow. Reborrowing the whole
            // slice for the drop record would invalidate the value pointer.
            let base = bytes.as_mut_ptr();
            let ptr = base.add(record_size).cast::<T>();
            ptr.write(val);
            if std::mem::needs_drop::<T>() {
                let record = base.cast::<ArenaDrop>();
                record.write(ArenaDrop {
                    next: std::ptr::null_mut(),
                    value: ptr.cast(),
                    drop_value: |value| std::ptr::drop_in_place(value.cast::<T>()),
                });
                self.state.link_drop(record);
            }
            &mut *ptr
        }
    }

    /// Allocate a zeroed slice without filling it. Fresh anonymous pages start at zero.
    /// The arena does not register destructors for the elements.
    #[inline]
    pub fn slice_zeroed<T: bytemuck::Zeroable>(&mut self, len: usize) -> &'link mut [T] {
        self.zeroed(len, Prefault::None)
    }

    /// Fault in one byte per 4 KiB span in allocation order before a counting sort.
    #[inline]
    pub fn slice_sparse_prefault<T: bytemuck::Zeroable>(&mut self, len: usize) -> &'link mut [T] {
        self.zeroed(len, Prefault::Serial)
    }

    /// Spread first-touch faults over 256 KiB runs before parallel scatter.
    #[inline]
    pub fn slice_parallel_prefault<T: bytemuck::Zeroable>(
        &mut self,
        par: &bald_par::Par,
        len: usize,
    ) -> &'link mut [T] {
        self.zeroed(len, Prefault::Parallel(par))
    }

    #[inline]
    fn zeroed<T: bytemuck::Zeroable>(&mut self, len: usize, prefault: Prefault<'_>) -> &'link mut [T] {
        const {
            assert!(!needs_drop::<T>(), "LinkArena::slice_zeroed: elements must not need drop");
            assert!(align_of::<T>() <= 8, "LinkArena::slice_zeroed: alignment above 8 unsupported");
        }
        let bytes = arena_array_size::<T>(len);
        let bytes = self.state.alloc(self.storage, bytes);
        match prefault {
            Prefault::Serial => touch_pages(bytes),
            Prefault::Parallel(par) if bytes.len() >= 8192 => {
                use rayon::prelude::*;
                par.chunks_mut(bytes, 256 << 10).with_max_len(1).for_each(touch_pages);
            }
            Prefault::None | Prefault::Parallel(_) => {}
        }
        // SAFETY: fresh, aligned, never-reused arena memory; anonymous-map
        // virgin pages are zero, and T: Zeroable makes all-zero bytes a
        // valid T.
        unsafe { std::slice::from_raw_parts_mut(bytes.as_mut_ptr().cast::<T>(), len) }
    }

    /// Bump-allocate uninitialized slots for builders that write a prefix once.
    pub fn slice_uninit<T>(&mut self, len: usize) -> &'link mut [MaybeUninit<T>] {
        const {
            assert!(align_of::<T>() <= 8, "LinkArena::slice_uninit: alignment above 8 unsupported");
        }
        let bytes = arena_array_size::<T>(len);
        let bytes = self.state.alloc(self.storage, bytes);
        // SAFETY: the arena returned fresh, 8-byte-aligned storage of exactly
        // the requested size. `MaybeUninit<T>` permits arbitrary contents.
        unsafe { std::slice::from_raw_parts_mut(bytes.as_mut_ptr().cast::<MaybeUninit<T>>(), len) }
    }
}

/// allocator-api2 Allocator backed by the link-owned thread-local arena, for
/// hash tables that live to the end of the link (resolve's interning
/// shards, COMDAT dedup). Individual deallocation is a no-op; LinkStorage
/// reclaims the arena in bulk.
///
/// Page backing is not a reason to move other collections here. Both this
/// arena and the global allocator follow bald_memory_advice: with huge pages
/// preferred, the global allocator's magazines are advised too.
#[derive(Clone)]
pub struct ArenaAlloc {
    storage: LinkStorage,
}

impl ArenaAlloc {
    pub fn new(storage: &LinkStorage) -> Self {
        Self { storage: storage.clone() }
    }
}

unsafe impl allocator_api2::alloc::Allocator for ArenaAlloc {
    fn allocate(
        &self,
        layout: std::alloc::Layout,
    ) -> Result<std::ptr::NonNull<[u8]>, allocator_api2::alloc::AllocError> {
        // The arena hands out 8-aligned memory; hashbrown's group scans
        // want 16. Over-allocate and round the pointer up — the slack is
        // retained with the rest of the arena.
        let align = layout.align();
        if align > 16 {
            return Err(allocator_api2::alloc::AllocError);
        }
        let extra = align.saturating_sub(8);
        let raw = ALIGN_ARENA.with(|a| a.alloc(&self.storage, checked_arena_add(layout.size(), extra)));
        let offset = raw.as_ptr().align_offset(align);
        Ok(std::ptr::NonNull::from(&mut raw[offset..][..layout.size()]))
    }
    unsafe fn deallocate(&self, _ptr: std::ptr::NonNull<u8>, _layout: std::alloc::Layout) {}
}

impl<'link> LinkArena<'_, 'link> {
    /// Bump-allocate a link-owned slice of `len` copies of `fill`: the
    /// malloc-free replacement for per-file `vec![fill; n]` tables that live
    /// for the rest of the link anyway.
    pub fn slice<T: Copy>(&mut self, len: usize, fill: T) -> &'link mut [T] {
        self.slice_with(len, |_| fill)
    }

    /// Initialize every slot once in index order. A panicking producer can
    /// neither publish a partial slice nor leave elements that need dropping.
    pub fn slice_with<T: Copy>(&mut self, len: usize, mut make: impl FnMut(usize) -> T) -> &'link mut [T] {
        let slots = self.slice_uninit::<T>(len);
        for (i, slot) in slots.iter_mut().enumerate() {
            slot.write(make(i));
        }
        // SAFETY: the loop initialized every element of this exclusive slice.
        unsafe { slots.assume_init_mut() }
    }

    pub fn copy_slice<T: Copy>(&mut self, source: &[T]) -> &'link mut [T] {
        self.slice_uninit::<T>(source.len()).write_copy_of_slice(source)
    }
}

/// Collect a fallible indexed parallel map without rayon's unindexed
/// fallible path. `collect::<Result<Vec<_>>>` on a parallel iterator funnels
/// every item through per-thread buffers and tree merges; collecting the
/// `Result`s positionally keeps the indexed write-each-slot-once path, and
/// the unwrap pass moves the values in parallel too.
pub fn par_collect_ok<T, I>(par: &bald_par::Par, iter: I) -> Result<Vec<T>>
where
    I: rayon::iter::IndexedParallelIterator<Item = Result<T>>,
    T: Send,
{
    use rayon::prelude::*;
    let failed = std::sync::atomic::AtomicBool::new(false);
    let tmp = iter
        .map(|result| {
            if result.is_err() {
                failed.store(true, std::sync::atomic::Ordering::Relaxed);
            }
            result
        })
        .collect::<Vec<_>>();
    let failed = failed.into_inner();
    unwrap_results(par, tmp, failed)
}

fn unwrap_results<T: Send>(par: &bald_par::Par, tmp: Vec<Result<T>>, failed: bool) -> Result<Vec<T>> {
    // Reuse the indexed buffer when doing so cannot retain a larger
    // allocation or change successful values' destructor ordering.
    if !needs_drop::<T>() && size_of::<T>() == size_of::<Result<T>>() && align_of::<T>() == align_of::<Result<T>>() {
        return tmp.into_iter().collect();
    }
    // Without an error, move every value in parallel: one per input file
    // is tens of thousands of records, which one thread copied into fresh
    // pages for 1.5 ms on Chrome release. An error keeps the serial path.
    use rayon::prelude::*;
    if !failed {
        return Ok(par.into_iter(tmp).map(|result| result.unwrap_or_else(|_| unreachable!())).collect());
    }
    let mut out = Vec::with_capacity(tmp.len());
    for r in tmp {
        out.push(r?);
    }
    Ok(out)
}

/// The bytes a GNU-indexed thin archive's missing member stands for until
/// it is extracted: GNU ld opens a thin member only then, and fails there.
/// Compared by content, as member bytes may be copied to realign them.
pub static MISSING_THIN_MEMBER: [u8; 32] = *b"\0bald: missing thin member \0\0\0\0\0";

pub fn is_missing_thin_member(data: &[u8]) -> bool {
    data.len() == MISSING_THIN_MEMBER.len() && data == MISSING_THIN_MEMBER
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_arena_core::MAX_ARENA_BYTES;
    use std::sync::atomic::AtomicUsize;

    #[derive(Debug)]
    struct CollectHeader<'a> {
        anchor: &'a u8,
        payload: [usize; 13],
    }

    #[test]
    fn same_layout_results_reuse_the_indexed_allocation() {
        let anchor = 7;
        let items: Vec<Result<CollectHeader<'_>>> =
            (0..1201).map(|i| Ok(CollectHeader { anchor: &anchor, payload: [i; 13] })).collect();
        assert_eq!(size_of::<CollectHeader<'_>>(), size_of::<Result<CollectHeader<'_>>>());
        let pointer = items.as_ptr() as usize;
        let capacity = items.capacity();
        let out = bald_test_support_par::par(|par| unwrap_results(par, items, false)).unwrap();
        assert_eq!(out.as_ptr() as usize, pointer);
        assert_eq!(out.capacity(), capacity);
        assert_eq!(out.len(), 1201);
        for (i, header) in out.iter().enumerate() {
            assert_eq!(header.payload, [i; 13]);
            assert_eq!(*header.anchor, 7);
        }
    }

    #[test]
    fn in_place_error_returns_the_first_error_and_drops_the_rest() {
        #[derive(Debug)]
        struct ErrorDrop(usize, Arc<AtomicUsize>);
        impl std::fmt::Display for ErrorDrop {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                write!(f, "error {}", self.0)
            }
        }
        impl std::error::Error for ErrorDrop {}
        impl Drop for ErrorDrop {
            fn drop(&mut self) {
                self.1.fetch_add(1, Ordering::Relaxed);
            }
        }
        let drops = Arc::new(AtomicUsize::new(0));
        let anchor = 7;
        let items = (0..5)
            .map(|i| {
                if i == 2 || i == 4 {
                    Err(anyhow::Error::new(ErrorDrop(i, drops.clone())))
                } else {
                    Ok(CollectHeader { anchor: &anchor, payload: [i; 13] })
                }
            })
            .collect();
        let error = bald_test_support_par::par(|par| unwrap_results(par, items, true)).unwrap_err();
        assert_eq!(error.to_string(), "error 2");
        assert_eq!(drops.load(Ordering::Relaxed), 1);
        drop(error);
        assert_eq!(drops.load(Ordering::Relaxed), 2);
    }

    #[test]
    #[should_panic(expected = "link arena allocation exceeds the addressable slice size")]
    fn arena_rounding_rejects_unaddressable_slices() {
        validate_arena_size(MAX_ARENA_BYTES + 1);
    }

    #[test]
    #[should_panic(expected = "link arena allocation exceeds the addressable slice size")]
    fn arena_array_size_rejects_multiplication_overflow() {
        arena_array_size::<u64>(usize::MAX);
    }

    #[test]
    fn zero_sized_arena_arrays_do_not_overflow() {
        assert_eq!(arena_array_size::<()>(usize::MAX), 0);
    }

    #[test]
    fn compact_arena_seeds_distinct_worker_blocks() {
        for workers in [4, 16] {
            let storage = LinkStorage::new();
            let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
            let arena = bald_test_support_par::install(&pool, |par| CompactArena::install_current_pool(par, &storage))
                .expect("compact reservation");
            let mut addresses = bald_test_support_par::broadcast(&pool, |_, _| {
                storage.with_arena(|arena| arena.alloc(8).as_mut_ptr() as usize)
            });
            addresses.sort_unstable();
            addresses.dedup();
            assert_eq!(addresses.len(), workers);
            assert_eq!(arena.bytes, workers * COMPACT_ARENA_BLOCK);
            assert_eq!(arena.block_bytes, COMPACT_ARENA_BLOCK);
            assert_eq!(arena.drop_heads.len(), workers);
            assert!(addresses.iter().all(|&address| (arena.base..arena.base + arena.bytes).contains(&address)));
        }
    }

    #[test]
    fn compact_start_handler_seeds_all_workers_without_replacing_live_ranges() {
        fn check<const BLOCK_BYTES: usize>(workers: usize) {
            let storage = LinkStorage::new();
            let seed = Arc::new(CompactArenaSeed::reserve_with_block::<BLOCK_BYTES>(storage.clone(), workers).unwrap());
            let start = seed.clone();
            let pool = rayon::ThreadPoolBuilder::new()
                .num_threads(workers)
                .start_handler(move |index| start.install_worker(index))
                .build()
                .unwrap();
            let addresses = bald_test_support_par::broadcast(&pool, |_, context| {
                let first = storage.with_arena(|arena| arena.alloc(8));
                first.fill(context.index() as u8 + 1);
                seed.install_worker(context.index());
                let second = storage.with_arena(|arena| arena.alloc(8));
                assert_eq!(first.as_ptr() as usize + 8, second.as_ptr() as usize);
                assert!(first.iter().all(|&byte| byte == context.index() as u8 + 1));
                first.as_ptr() as usize
            });
            for (index, address) in addresses.into_iter().enumerate() {
                assert_eq!(address, seed.base + index * BLOCK_BYTES);
            }
        }
        check::<{ 256 * 1024 }>(8);
        check::<{ 512 * 1024 }>(16);
        check::<{ 8 << 20 }>(8);
    }

    #[test]
    fn compact_seed_duplicate_claims_on_other_threads_cannot_alias() {
        let storage = LinkStorage::new();
        let seed = CompactArenaSeed::reserve(storage.clone(), 1).unwrap();
        let barrier = bald_par::Barrier::new(8);
        let buffers = std::thread::scope(|scope| {
            let jobs: Vec<_> = (0..8u8)
                .map(|index| {
                    let (storage, seed, barrier) = (&storage, &seed, &barrier);
                    scope.spawn(move || {
                        barrier.wait();
                        seed.install_worker(0);
                        let bytes = storage.with_arena(|arena| arena.alloc(8));
                        bytes.fill(index);
                        (index, bytes)
                    })
                })
                .collect();
            jobs.into_iter().map(|job| job.join().unwrap()).collect::<Vec<_>>()
        });
        assert_eq!(buffers.iter().filter(|(_, bytes)| bytes.as_ptr() as usize == seed.base).count(), 1);
        for (index, bytes) in buffers {
            assert!(bytes.iter().all(|&byte| byte == index));
        }
    }

    #[test]
    fn compact_seed_owns_mapping_until_its_last_storage_handle_drops() {
        let storage = LinkStorage::new();
        let weak = storage.downgrade();
        let seed = CompactArenaSeed::reserve(storage.clone(), 1).unwrap();
        drop(storage);
        assert!(weak.upgrade().is_some());
        seed.install_worker(0);
        seed.storage.with_arena(|arena| arena.alloc(8).fill(42));
        drop(seed);
        assert!(weak.upgrade().is_none());
    }
}
