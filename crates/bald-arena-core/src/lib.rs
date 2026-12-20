#[cfg(unix)]
use bald_memory_advice::reservation::{ARENA_ALIGNMENT, Reservation};
use std::cell::Cell;
use std::mem::size_of;
use std::ptr::NonNull;
use std::sync::atomic::{AtomicPtr, AtomicUsize, Ordering};
use std::sync::{Arc, Weak};

// Rust slices may not describe more than `isize::MAX` bytes. Leave enough
// headroom for the arena's eight-byte bump alignment as well.
pub const MAX_ARENA_BYTES: usize = (isize::MAX as usize) & !7;

#[cold]
#[inline(never)]
fn arena_capacity_overflow() -> ! {
    panic!("link arena allocation exceeds the addressable slice size")
}

#[inline(always)]
pub fn validate_arena_size(bytes: usize) -> usize {
    if bytes > MAX_ARENA_BYTES {
        arena_capacity_overflow();
    }
    bytes
}

#[inline(always)]
pub fn arena_array_size<T>(len: usize) -> usize {
    let element = size_of::<T>();
    if element != 0 && len > MAX_ARENA_BYTES / element {
        arena_capacity_overflow();
    }
    len * element
}

#[inline(always)]
pub fn checked_arena_add(left: usize, right: usize) -> usize {
    left.checked_add(right).filter(|&size| size <= MAX_ARENA_BYTES).unwrap_or_else(|| arena_capacity_overflow())
}

#[inline(always)]
fn rounded_valid_arena_size(bytes: usize) -> usize {
    debug_assert!(bytes <= MAX_ARENA_BYTES);
    (bytes + 7) & !7
}

#[repr(C)]
pub struct OwnedHeader {
    next: *mut OwnedHeader,
    drop: unsafe fn(*mut OwnedHeader),
}

#[repr(C)]
struct Owned<T> {
    header: OwnedHeader,
    value: T,
}

/// Storage retained for exactly one link.
#[derive(Clone)]
pub struct StorageOwner {
    // Kept beside the Arc to avoid a dependent load on every bump allocation.
    id: usize,
    arena_counter: Option<Arc<bald_arena_counter::ArenaCounter>>,
    inner: Arc<StorageOwnerInner>,
}

pub struct StorageOwnerInner {
    owned: AtomicPtr<OwnedHeader>,
    name_hash: bald_input_name::NameHashContext,
    one_shot: bool,
    mappings: AtomicPtr<Mapping>,
}

impl StorageOwner {
    pub fn downgrade(&self) -> Weak<StorageOwnerInner> {
        Arc::downgrade(&self.inner)
    }

    pub fn new() -> Self {
        Self::with_policy::<false>()
    }

    /// The single-link executable can skip teardown on process exit.
    /// Embedders should use `new` for scoped destruction.
    pub fn new_one_shot() -> Self {
        Self::with_policy::<true>()
    }

    pub fn with_arena_counter(mut self, counter: Arc<bald_arena_counter::ArenaCounter>) -> Self {
        self.arena_counter = Some(counter);
        self
    }

    fn with_policy<const ONE_SHOT: bool>() -> Self {
        static NEXT_ID: AtomicUsize = AtomicUsize::new(1);
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        assert_ne!(id, 0, "link-storage identifier overflow");
        Self {
            id,
            arena_counter: None,
            inner: Arc::new(StorageOwnerInner {
                owned: AtomicPtr::new(std::ptr::null_mut()),
                name_hash: bald_input_name::NameHashContext::default(),
                one_shot: ONE_SHOT,
                mappings: AtomicPtr::new(std::ptr::null_mut()),
            }),
        }
    }

    pub fn is_one_shot(&self) -> bool {
        self.inner.one_shot
    }

    pub fn name_hash(&self) -> &bald_input_name::NameHashContext {
        &self.inner.name_hash
    }

    pub fn retain<T: Send + 'static>(&self, value: T) -> &T {
        // SAFETY: an owned 'static value cannot borrow expired stack data.
        unsafe { self.retain_borrowed(value) }
    }
    /// Retain a borrowed record that needs no destruction.
    #[inline]
    pub fn retain_no_drop<'link, T: Send + 'link>(&'link self, value: T) -> &'link T {
        const { assert!(!std::mem::needs_drop::<T>()) }
        // SAFETY: teardown cannot read the record's borrows without drop glue.
        unsafe { self.retain_borrowed(value) }
    }
    /// Retain a vector in place, allowing its elements to borrow input.
    #[inline]
    pub fn retain_copy_slice<'link, T: Copy + Send + 'link>(&'link self, rows: Vec<T>) -> &'link [T] {
        // SAFETY: Copy elements have no destructors. Dropping the vector only frees its buffer.
        unsafe { self.retain_borrowed(rows) }.as_slice()
    }
    /// Retain a value containing link-owned borrows.
    /// # Safety
    /// Any borrowed data accessed during destruction must remain live until
    /// this owner's final clone is destroyed, regardless of the return borrow.
    pub unsafe fn retain_borrowed<'link, T: Send + 'link>(&'link self, value: T) -> &'link T {
        let node = self.retain_ptr(value);
        // SAFETY: the node is retained until `self` is dropped, and the
        // returned borrow prevents that drop while the reference is live.
        unsafe { node.as_ref() }
    }

    pub fn retain_mapping(&self, mapping: Mapping) -> &Mapping {
        let mapping = self.retain(mapping);
        let pointer = mapping as *const Mapping as *mut Mapping;
        let mut head = self.inner.mappings.load(Ordering::Relaxed);
        loop {
            mapping.next.store(head, Ordering::Relaxed);
            match self.inner.mappings.compare_exchange_weak(head, pointer, Ordering::Release, Ordering::Relaxed) {
                Ok(_) => return mapping,
                Err(actual) => head = actual,
            }
        }
    }

    /// Discard arena pages and `heap`, then exit without running destructors.
    /// # Safety
    /// All link work, reports, persistence and scoped destructors must be done.
    /// No thread may subsequently access arena contents. The owner and mapping
    /// metadata must remain retained outside the arenas until process exit.
    /// After `before_exit`, nothing but this exit may use the heap region.
    /// `read_only` lists page-aligned ranges of read-only file mappings that
    /// are never read again; they are discarded alongside the arenas.
    #[cfg(target_os = "linux")]
    pub unsafe fn exit_after_arena_cleanup(
        &self,
        workers: usize,
        heap: Option<(usize, usize)>,
        read_only: &[(usize, usize)],
        before_exit: impl FnOnce(),
    ) -> ! {
        assert!(self.is_one_shot());
        let mut chunks = read_only.to_vec();
        let mut bytes = read_only.iter().fold(0usize, |n, &(_, len)| n.saturating_add(len));
        let mut next = self.inner.mappings.load(Ordering::Acquire);
        while !next.is_null() {
            // SAFETY: this owner's retained mapping records are stable and live.
            let mapping = unsafe { &*next };
            let size = mapping.size();
            bytes = bytes.saturating_add(size);
            for offset in (0..size).step_by(128 << 20) {
                chunks.push((mapping.address() as usize + offset, (size - offset).min(128 << 20)));
            }
            next = mapping.next.load(Ordering::Relaxed);
        }
        let heap = heap.filter(|(start, end)| end.saturating_sub(*start) >= 256 << 20);
        let total = bytes.saturating_add(heap.map_or(0, |(start, end)| end - start));
        if bytes < 256 << 20 && heap.is_none() {
            before_exit();
            std::process::exit(0)
        }
        // Four workers suffice for a small heap, but inputs handed over by
        // the link took up to 32 pool workers before joining this pass;
        // capping them at four cost small release links 2-4% on devbox.
        let small = total < 2 << 30 && read_only.is_empty();
        let workers = workers.clamp(1, if small { 4 } else { 16 });
        // SAFETY: forwarded from this function's contract.
        unsafe { exit::discard_and_exit(&chunks, workers, heap, before_exit) }
    }

    fn retain_ptr<'link, T: Send + 'link>(&'link self, value: T) -> std::ptr::NonNull<T> {
        unsafe fn drop_owned<T>(header: *mut OwnedHeader) {
            // SAFETY: `header` is the first field of the `Owned<T>` allocated
            // by `retain`, and each list node is removed and dropped once.
            unsafe { drop(Box::from_raw(header.cast::<Owned<T>>())) };
        }

        let node = Box::into_raw(Box::new(Owned {
            header: OwnedHeader { next: std::ptr::null_mut(), drop: drop_owned::<T> },
            value,
        }));
        const { assert!(std::mem::offset_of!(Owned<T>, header) == 0) }
        let header = node.cast::<OwnedHeader>();
        let mut head = self.inner.owned.load(Ordering::Relaxed);
        loop {
            // SAFETY: no other thread can reach `header` before the successful
            // compare-exchange publishes it.
            unsafe { (*header).next = head };
            match self.inner.owned.compare_exchange_weak(head, header, Ordering::Release, Ordering::Relaxed) {
                Ok(_) => break,
                Err(actual) => head = actual,
            }
        }
        // SAFETY: Box never yields a null pointer, and `value` remains within
        // the retained node until this storage is dropped.
        unsafe { std::ptr::NonNull::new_unchecked(&raw mut (*node).value) }
    }
}

impl Default for StorageOwner {
    fn default() -> Self {
        Self::new()
    }
}

impl Drop for StorageOwnerInner {
    fn drop(&mut self) {
        let mut node = self.owned.swap(std::ptr::null_mut(), Ordering::Acquire);
        while !node.is_null() {
            // SAFETY: exclusive `&mut self` prevents concurrent publication;
            // every node belongs to this list and carries its exact drop fn.
            unsafe {
                let next = (*node).next;
                ((*node).drop)(node);
                node = next;
            }
        }
    }
}

#[cfg(target_os = "linux")]
mod exit;

/// A thread-local bump arena handing out link-owned, 8-byte-aligned ranges.
/// Archive members are only 2-byte aligned, so each object's structural
/// tables must be copied to an aligned buffer before being `Pod`-cast; bumping
/// from a few large blocks replaces thousands of heap allocations.
pub struct AlignArena {
    /// Link owner whose block `cur..end` belongs to. A new link resets these
    /// pointers before allocating, so sequential in-process links cannot
    /// write into a previous owner's storage.
    owner: Cell<usize>,
    /// Next free byte of the current block. Always 8-aligned; dangling (not
    /// null — zero-length allocs return it as a slice pointer) at startup.
    cur: Cell<*mut u8>,
    end: Cell<*mut u8>,
    /// Destructor chain for values allocated from the current block. Compact
    /// arenas give every worker its own head, so linking a value is a plain
    /// worker-local pointer update rather than a contended atomic operation.
    drops: Cell<*const DropHead>,
    /// Blocks this arena has mapped for its owner; sizes the next block.
    blocks: Cell<u32>,
}

/// Opt-in `--stats` accounting, kept out of line so the inlined allocation
/// fast path is the same size whether or not a counter is attached.
#[cold]
#[inline(never)]
fn count_arena_bytes(counter: &bald_arena_counter::ArenaCounter, len: usize) {
    counter.add(len);
}

impl AlignArena {
    pub fn owns(&self, storage: &StorageOwner) -> bool {
        self.owner.get() == storage.id
    }

    /// Distinct while the owner keeps its blocks live, even if a new
    /// block starts exactly where the old one ended.
    #[inline]
    pub fn block_id(&self) -> usize {
        self.end.get().addr()
    }

    /// First block size; each later block doubles, up to `MAX_BLOCK_SHIFT`.
    const BLOCK: usize = 2 * 1024 * 1024;
    /// Largest block growth step: 2 MiB << 4 = 32 MiB.
    const MAX_BLOCK_SHIFT: u32 = 4;
    /// Smallest block given transparent huge pages. A huge-page fault zeroes
    /// all 2 MiB at once, so only arenas past 14 MiB, or single allocations
    /// this large, use enough of each page to repay it. Workers of a pool this
    /// wide fault small-page blocks; a narrower pool or the main thread keeps
    /// huge pages, since a single worker uses each page it faults.
    #[cfg(unix)]
    fn huge_advice_min() -> usize {
        // Off a pool there is no index, so this never starts the global pool.
        let workers = rayon::current_thread_index().map(|_| rayon::current_num_threads());
        bald_memory_advice::arena_huge_min(workers)
    }
    pub const fn new() -> Self {
        let dangling = std::ptr::dangling_mut::<u64>().cast::<u8>();
        AlignArena {
            owner: Cell::new(0),
            cur: Cell::new(dangling),
            end: Cell::new(dangling),
            drops: Cell::new(std::ptr::null()),
            blocks: Cell::new(0),
        }
    }

    #[inline]
    fn select(&self, storage: &StorageOwner) {
        if self.owner.get() != storage.id {
            let dangling = std::ptr::dangling_mut::<u64>().cast::<u8>();
            self.owner.set(storage.id);
            self.cur.set(dangling);
            self.end.set(dangling);
            self.drops.set(std::ptr::null());
            self.blocks.set(0);
        }
    }

    /// Reserve `len` bytes, 8-byte aligned and zero-filled. The returned slice
    /// is exactly `len` bytes; any padding up to the 8-byte bump boundary stays
    /// within the block and zeroed.
    #[inline]
    #[expect(clippy::mut_from_ref, reason = "the thread-local monotonic bump pointer returns a fresh disjoint range")]
    pub fn alloc<'link>(&self, storage: &'link StorageOwner, len: usize) -> &'link mut [u8] {
        let len = validate_arena_size(len);
        self.select(storage);
        if let Some(counter) = &storage.arena_counter {
            count_arena_bytes(counter, len);
        }
        let need = rounded_valid_arena_size(len);
        let cur = self.cur.get();
        // The free tail; zero at startup (cur == end == dangling).
        if need > self.end.get() as usize - cur as usize {
            return self.alloc_slow(storage, len, need);
        }
        // SAFETY: `cur..cur+need` lies inside the current retained, zeroed
        // block and is never handed out again (the bump below).
        unsafe {
            self.cur.set(cur.add(need));
            std::slice::from_raw_parts_mut(cur, len)
        }
    }

    /// Reserve bytes for a dense stream of copies. At a huge-page boundary,
    /// use the stream's budget to advise only a whole page in this block.
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[expect(clippy::mut_from_ref, reason = "alloc reserves a fresh disjoint range")]
    pub fn alloc_dense<'link>(
        &self,
        storage: &'link StorageOwner,
        len: usize,
        budget: &AtomicUsize,
    ) -> &'link mut [u8] {
        let data = self.alloc(storage, len);
        let start = data.as_mut_ptr();
        let offset = start as usize;
        if offset.is_multiple_of(Self::BLOCK)
            && (self.end.get() as usize).saturating_sub(offset) >= Self::BLOCK
            && budget.try_update(Ordering::Relaxed, Ordering::Relaxed, |left| left.checked_sub(Self::BLOCK)).is_ok()
        {
            // SAFETY: this aligned page belongs to the current arena block.
            // Advice neither reads nor writes the allocation's neighbors.
            unsafe { bald_memory_advice::large_heap(start.cast(), Self::BLOCK) };
        }
        data
    }

    /// `alloc`, for a buffer its caller fills completely straight away, such
    /// as a transcoded input image. Arena blocks stay on small pages because
    /// workers use them only partly (see `bald_memory_advice::arena`), but a
    /// stream of filled buffers uses whole 2 MiB pages, so in a narrow pool
    /// (`bald_memory_advice::filled_huge_pages`) they take huge pages from
    /// the large-buffer budget: from the first page boundary in the buffer
    /// through the page holding its end, which the worker's next allocations
    /// continue to fill. The page holding its start was advised by the
    /// previous filled buffer, if one ended there.
    #[inline]
    #[cfg_attr(target_os = "linux", expect(clippy::mut_from_ref, reason = "alloc reserves a fresh disjoint range"))]
    pub fn alloc_filled<'link>(&self, storage: &'link StorageOwner, len: usize) -> &'link mut [u8] {
        let data = self.alloc(storage, len);
        #[cfg(target_os = "linux")]
        if data.len() >= Self::FILLED_MIN
            && bald_memory_advice::filled_huge_pages(
                rayon::current_thread_index().map(|_| rayon::current_num_threads()),
            )
        {
            let start = data.as_mut_ptr() as usize;
            let block_end = self.end.get() as usize & !(Self::BLOCK - 1);
            let advised = start.next_multiple_of(Self::BLOCK);
            let end = (start + data.len()).next_multiple_of(Self::BLOCK).min(block_end);
            if end > advised {
                // SAFETY: whole pages of the current retained arena block;
                // advice neither reads nor writes any allocation's bytes.
                unsafe { bald_memory_advice::large_heap(advised as *mut libc::c_void, end - advised) };
            }
        }
        data
    }

    /// Smallest `alloc_filled` buffer worth an advice call.
    #[cfg(target_os = "linux")]
    const FILLED_MIN: usize = 256 * 1024;

    /// Start a fresh block and serve `len` from it. Any tail left in the old
    /// block is abandoned (at most a probe's worth — see `mmap_input`).
    #[cold]
    #[expect(clippy::mut_from_ref, reason = "a newly retained arena block provides a fresh disjoint range")]
    fn alloc_slow<'link>(&self, storage: &'link StorageOwner, len: usize, need: usize) -> &'link mut [u8] {
        // Each block costs mmap/munmap/madvise calls under the process-wide
        // mmap_lock, so a busy arena doubles its block size up to 32 MiB.
        // Untouched tails cost no memory.
        let blocks = self.blocks.get();
        self.blocks.set(blocks.saturating_add(1));
        let block_size = Self::BLOCK << blocks.min(Self::MAX_BLOCK_SHIFT);
        #[cfg(target_os = "linux")]
        if need <= bald_arena_stock::SIZE
            && let Some(addr) = bald_arena_stock::take()
        {
            // SAFETY: a fresh, populated, zeroed anonymous block no one else holds.
            unsafe {
                let mapping = storage.retain_mapping(Mapping::new(addr as *mut u8, bald_arena_stock::SIZE, 1));
                let start = mapping.address();
                self.drops.set(&mapping.drop_heads[0]);
                self.end.set(start.add(mapping.size()));
                self.cur.set(start.add(need));
                return std::slice::from_raw_parts_mut(start, len);
            }
        }
        let block = Self::map_block(storage, need.max(block_size));
        let start = block.bytes.as_mut_ptr();
        self.drops.set(block.drops);
        // SAFETY: fresh block of at least `need` bytes.
        unsafe {
            self.end.set(start.add(block.bytes.len()));
            self.cur.set(start.add(need));
            std::slice::from_raw_parts_mut(start, len)
        }
    }

    /// Seed a fresh worker with its compact first block. A thread that has
    /// already allocated must retain its existing bump pointers; replacing
    /// them would let later allocations overwrite live arena data.
    /// # Safety
    /// The aligned, zeroed block and drop head must belong to storage and
    /// remain exclusively assigned to this arena until storage is dropped.
    pub unsafe fn install_compact_block(&self, storage: &StorageOwner, block: &mut [u8], drops: &DropHead) {
        self.select(storage);
        let dangling = std::ptr::dangling_mut::<u64>().cast::<u8>();
        if !std::ptr::eq(self.cur.get(), dangling) || !std::ptr::eq(self.end.get(), dangling) {
            return;
        }
        let start = block.as_mut_ptr();
        // SAFETY: `block` is a fresh reservation retained by StorageOwner.
        unsafe {
            self.cur.set(start);
            self.end.set(start.add(block.len()));
            self.drops.set(drops);
        }
    }

    #[inline]
    /// # Safety
    /// The initialized record and its `Send` value must belong to this arena, and
    /// may be linked only once before its storage owner is dropped.
    pub unsafe fn link_drop(&self, record: *mut ArenaDrop) {
        let head = self.drops.get();
        debug_assert!(!head.is_null());
        // SAFETY: each arena/head pair is mutated by one worker only. Final
        // StorageOwner destruction cannot run until all storage borrows end.
        unsafe {
            let head = &*head;
            (*record).next = head.0.load(Ordering::Relaxed);
            head.0.store(record, Ordering::Relaxed);
        }
    }

    /// Shrink the latest allocation and scrub its written tail.
    /// # Safety
    /// `buf` must be the whole latest allocation from this arena, with no
    /// outstanding tail borrows. Every byte past `dirtied` must be zero.
    pub unsafe fn shrink_last<'link>(&self, buf: &'link mut [u8], used: usize, dirtied: usize) -> &'link mut [u8] {
        assert!(dirtied <= buf.len() && used <= dirtied);
        let need_old = rounded_valid_arena_size(buf.len());
        let need_new = rounded_valid_arena_size(used);
        let end = buf.as_mut_ptr().wrapping_add(need_old);
        assert!(std::ptr::eq(end, self.cur.get()), "shrink_last: not the latest allocation");
        // Scrub from `used`: `grow_last` hands the kept padding out again.
        if dirtied > used {
            buf[used..dirtied].fill(0);
        }
        // Keep the block pointer's provenance for later allocations.
        self.cur.set(self.cur.get().wrapping_sub(need_old - need_new));
        &mut buf[..used]
    }

    /// Extend the latest allocation into the block's zeroed free tail.
    /// # Safety
    /// `buf` must be the complete allocation in this block, with no
    /// outstanding references to it or its extension. On success only the
    /// returned pointer may be used to access the grown allocation.
    pub unsafe fn grow_last(&self, buf: NonNull<[u8]>, len: usize) -> Option<NonNull<[u8]>> {
        let len = validate_arena_size(len);
        // Derive the larger range from the pointer into the entire block.
        // The pointer in buf covers only the original allocation.
        let start = self.cur.get().wrapping_sub(rounded_valid_arena_size(buf.len()));
        if len < buf.len()
            || !std::ptr::eq(start, buf.as_ptr().cast())
            || rounded_valid_arena_size(len) > self.end.get() as usize - start as usize
        {
            return None;
        }
        let bytes = NonNull::slice_from_raw_parts(NonNull::new(start)?, len);
        self.cur.set(start.wrapping_add(rounded_valid_arena_size(len)));
        Some(bytes)
    }

    /// Ask for transparent huge pages over a 2 MiB-aligned block. Linux-only:
    /// Darwin has no `madvise` opt-in, and the alignment alone still helps.
    #[inline]
    #[cfg(unix)]
    fn advise_huge(_addr: *mut libc::c_void, _size: usize) {
        #[cfg(target_os = "linux")]
        unsafe {
            bald_memory_advice::arena(_addr, _size);
        }
    }

    /// Keep a block below `huge_advice_min` on small pages even where THP is
    /// enabled system-wide.
    #[inline]
    #[cfg(unix)]
    fn advise_small(_addr: *mut u8, _size: usize) {
        // Only THP's `always` mode backs unadvised memory with huge pages.
        // Elsewhere the advice is a wasted syscall that splits the VMA under
        // the exclusive mmap lock while other workers fault pages in.
        #[cfg(target_os = "linux")]
        if thp_always() {
            unsafe {
                libc::madvise(_addr.cast(), _size, libc::MADV_NOHUGEPAGE);
            }
        }
    }

    /// mmap a zeroed block. Large blocks are 2 MiB-aligned (by over-mapping
    /// and trimming) so THP can back them. The block stays mapped until its
    /// owner is destroyed.
    #[cfg(unix)]
    fn map_block<'link>(storage: &'link StorageOwner, bytes: usize) -> ArenaBlock<'link> {
        // Darwin has no advice to withhold, so only its alignment matters.
        let small_pages = if cfg!(target_os = "linux") { Self::huge_advice_min() } else { ARENA_ALIGNMENT };
        // Skip two trim syscalls when huge pages cannot back the block.
        // Miri models a mapping as one allocation and cannot trim it with partial munmap.
        if cfg!(miri) || bytes < small_pages {
            if let Some(mapping) = Mapping::anonymous(bytes, 1) {
                if !cfg!(miri) && bytes >= ARENA_ALIGNMENT {
                    Self::advise_small(mapping.address(), bytes);
                }
                let mapping = storage.retain_mapping(mapping);
                // SAFETY: the new mapping is writable, retained and unshared.
                unsafe {
                    return ArenaBlock {
                        bytes: std::slice::from_raw_parts_mut(mapping.address(), mapping.size()),
                        drops: &mapping.drop_heads[0],
                    };
                }
            }
            let mut block = storage.retain_ptr(HeapBlock::new(bytes));
            // SAFETY: retain_ptr returned a new node not exposed elsewhere.
            let block = unsafe { block.as_mut() };
            return ArenaBlock {
                bytes: &mut bytemuck::cast_slice_mut(&mut block.words)[..bytes],
                drops: &block.drop_head,
            };
        }
        let size = bytes.checked_next_multiple_of(ARENA_ALIGNMENT).unwrap_or_else(|| arena_capacity_overflow());
        let mapping_size = checked_arena_add(size, ARENA_ALIGNMENT);
        let Some(region) = Reservation::anonymous(mapping_size) else {
            // Fall back to the allocator. 8-byte alignment still holds.
            let mut block = storage.retain_ptr(HeapBlock::new(size));
            // SAFETY: retain_ptr returned a new node not exposed elsewhere.
            let block = unsafe { block.as_mut() };
            return ArenaBlock { bytes: bytemuck::cast_slice_mut(&mut block.words), drops: &block.drop_head };
        };
        let region = region.trim_for_arena().unwrap_or_else(|| arena_capacity_overflow());
        Self::advise_huge(region.address().cast(), size);
        let mapping = storage.retain_mapping(Mapping::from_reservation(region, 1));
        // SAFETY: the retained aligned region is fresh and writable.
        ArenaBlock {
            bytes: unsafe { std::slice::from_raw_parts_mut(mapping.address(), mapping.size()) },
            drops: &mapping.drop_heads[0],
        }
    }

    /// `VirtualAlloc` returns committed, demand-zero memory without eagerly touching it.
    #[cfg(windows)]
    fn map_block<'link>(storage: &'link StorageOwner, bytes: usize) -> ArenaBlock<'link> {
        use windows_sys::Win32::System::Memory::{MEM_COMMIT, MEM_RESERVE, PAGE_READWRITE, VirtualAlloc};

        let size = bytes.checked_next_multiple_of(64 * 1024).unwrap_or_else(|| arena_capacity_overflow());
        let raw = unsafe { VirtualAlloc(std::ptr::null_mut(), size, MEM_RESERVE | MEM_COMMIT, PAGE_READWRITE) };
        if raw.is_null() {
            let mut block = storage.retain_ptr(HeapBlock::new(size));
            // SAFETY: retain_ptr returned a new node not exposed elsewhere.
            let block = unsafe { block.as_mut() };
            return ArenaBlock {
                bytes: &mut bytemuck::cast_slice_mut(&mut block.words)[..size],
                drops: &block.drop_head,
            };
        }
        // SAFETY: VirtualAlloc returned a private, writable, demand-zero
        // allocation of exactly `size` bytes, now owned by the mapping.
        let mapping = storage.retain_mapping(unsafe { Mapping::new(raw.cast::<u8>(), size, 1) });
        ArenaBlock {
            bytes: unsafe { std::slice::from_raw_parts_mut(mapping.address(), mapping.size()) },
            drops: &mapping.drop_heads[0],
        }
    }
}

struct ArenaBlock<'link> {
    bytes: &'link mut [u8],
    drops: *const DropHead,
}

/// One worker's destructor chain. Publication is worker-local and relaxed;
/// the atomic pointer only makes the head `Send`/`Sync` so `StorageOwner` can
/// destroy it from another thread.
pub struct DropHead(AtomicPtr<ArenaDrop>);

impl DropHead {
    fn new() -> Self {
        Self(AtomicPtr::new(std::ptr::null_mut()))
    }

    /// # Safety
    /// No worker may still access these records or their retained values.
    unsafe fn drain(&self) {
        // SAFETY: StorageOwner is being destroyed, so no arena can still
        // publish records into this head.
        let mut record = self.0.swap(std::ptr::null_mut(), Ordering::Relaxed);
        while !record.is_null() {
            unsafe {
                let next = (*record).next;
                ((*record).drop_value)((*record).value);
                record = next;
            }
        }
    }
}

#[repr(C)]
pub struct ArenaDrop {
    pub next: *mut ArenaDrop,
    pub value: *mut u8,
    pub drop_value: unsafe fn(*mut u8),
}

pub struct HeapBlock {
    // Drop records must run while their arena addresses are still allocated.
    drop_head: DropHead,
    words: Vec<u64>,
}

impl HeapBlock {
    fn new(bytes: usize) -> Self {
        debug_assert!(bytes <= MAX_ARENA_BYTES && bytes.is_multiple_of(8));
        Self { drop_head: DropHead::new(), words: vec![0u64; bytes / 8] }
    }
}

impl Drop for HeapBlock {
    fn drop(&mut self) {
        unsafe { self.drop_head.drain() };
    }
}

/// Return a private, demand-zero, read-write mapping of `bytes`, or `None` if the kernel refuses it.
#[cfg(unix)]
pub fn map_anonymous(bytes: usize) -> Option<*mut u8> {
    Reservation::anonymous(bytes).map(Reservation::into_raw)
}

pub struct Mapping {
    #[cfg(unix)]
    region: Reservation,
    #[cfg(not(unix))]
    address: AtomicPtr<u8>,
    next: AtomicPtr<Mapping>,
    #[cfg(not(unix))]
    size: usize,
    drop_heads: Vec<DropHead>,
}

impl Mapping {
    pub fn drop_heads(&self) -> &[DropHead] {
        &self.drop_heads
    }

    /// # Safety
    /// The caller transfers a live, uniquely owned OS mapping of this size.
    pub unsafe fn new(address: *mut u8, size: usize, heads: usize) -> Self {
        #[cfg(unix)]
        // SAFETY: the caller transfers the complete live mapping.
        return Self::from_reservation(unsafe { Reservation::from_raw(address, size) }, heads);
        #[cfg(not(unix))]
        Self {
            address: AtomicPtr::new(address),
            next: AtomicPtr::new(std::ptr::null_mut()),
            size,
            drop_heads: (0..heads).map(|_| DropHead::new()).collect(),
        }
    }

    #[cfg(unix)]
    #[inline]
    pub fn anonymous(bytes: usize, heads: usize) -> Option<Self> {
        Some(Self::from_reservation(Reservation::anonymous(bytes)?, heads))
    }

    #[cfg(unix)]
    #[inline]
    fn from_reservation(region: Reservation, heads: usize) -> Self {
        Self {
            region,
            next: AtomicPtr::new(std::ptr::null_mut()),
            drop_heads: (0..heads).map(|_| DropHead::new()).collect(),
        }
    }

    #[inline]
    pub fn address(&self) -> *mut u8 {
        #[cfg(unix)]
        return self.region.address();
        #[cfg(not(unix))]
        self.address.load(Ordering::Relaxed)
    }

    #[inline]
    fn size(&self) -> usize {
        #[cfg(unix)]
        return self.region.size();
        #[cfg(not(unix))]
        self.size
    }

    /// # Safety
    /// All workers and borrows into this mapping must have finished.
    unsafe fn drain_drops(&self) {
        for head in &self.drop_heads {
            unsafe { head.drain() };
        }
    }
}

#[cfg(unix)]
impl Drop for Mapping {
    fn drop(&mut self) {
        // SAFETY: workers and borrows have ended. Field destruction releases
        // the range after all arena values have been dropped.
        unsafe { self.drain_drops() };
    }
}

#[cfg(windows)]
impl Drop for Mapping {
    fn drop(&mut self) {
        use windows_sys::Win32::System::Memory::{MEM_RELEASE, VirtualFree};
        unsafe {
            self.drain_drops();
            VirtualFree(self.address().cast(), 0, MEM_RELEASE);
        }
    }
}

impl Default for AlignArena {
    fn default() -> Self {
        Self::new()
    }
}

/// Whether transparent huge pages back all anonymous memory by default.
#[cfg(target_os = "linux")]
fn thp_always() -> bool {
    static ALWAYS: bald_par::Once<bool> = bald_par::Once::new();
    *ALWAYS.get_or_init(|| {
        std::fs::read("/sys/kernel/mm/transparent_hugepage/enabled").map_or(true, |mode| mode.starts_with(b"[always]"))
    })
}
