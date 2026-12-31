//! Diagnostic host. All backing files are private to this process. None
//! is written after a shared read mapping has been created.
use bald_arena_counter::ArenaCounter;
use bald_bumpalloc::Bump;
use bald_input_binary_object::mapped_binary_object;
use bald_input_storage::LinkStorage;
use memmap2::{Mmap, MmapOptions};
use std::alloc::{GlobalAlloc, Layout};
use std::io::{self, Write};
use std::path::Path;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

struct Meter;
static ALLOCS: AtomicUsize = AtomicUsize::new(0);
static FREES: AtomicUsize = AtomicUsize::new(0);
static REALLOCS: AtomicUsize = AtomicUsize::new(0);
#[global_allocator]
static GLOBAL: Meter = Meter;

// SAFETY: identical calls to the production allocator. These counters
// neither allocate nor change the address, size, alignment or lifetime.
unsafe impl GlobalAlloc for Meter {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ALLOCS.fetch_add(1, Relaxed);
        unsafe { Bump.alloc(layout) }
    }
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        ALLOCS.fetch_add(1, Relaxed);
        unsafe { Bump.alloc_zeroed(layout) }
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        REALLOCS.fetch_add(1, Relaxed);
        unsafe { Bump.realloc(ptr, layout, size) }
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        FREES.fetch_add(1, Relaxed);
        unsafe { Bump.dealloc(ptr, layout) }
    }
}

#[repr(C)]
pub struct Request {
    kind: u8,
    len: usize,
    seed: u32,
}

struct Images {
    _storage: LinkStorage,
    input: Mmap,
    object: *const u8,
    len: usize,
    scratch: *const u8,
}

pub struct Owner {
    result: Result<Images, i32>,
}

fn backing(len: usize, seed: u8, private: bool) -> io::Result<Mmap> {
    let mut file = tempfile::tempfile()?;
    let page: [u8; 4096] = std::array::from_fn(|i| seed.wrapping_add(i as u8));
    for offset in (0..len).step_by(page.len()) {
        file.write_all(&page[..(len - offset).min(page.len())])?;
    }
    // SAFETY: private file created above. Its last writable fd closes
    // before any slice can escape. The private case must refuse remapping.
    unsafe { if private { MmapOptions::new().map_copy_read_only(&file) } else { Mmap::map(&file) } }
}

const SCRATCH: usize = 32771;

fn create(request: Request) -> Result<Images, i32> {
    if request.kind == 3 {
        return Err(std::fs::File::open("").unwrap_err().raw_os_error().unwrap_or(libc::EIO));
    }
    if request.len == 0 || request.len > 16 << 20 || request.kind > 2 {
        return Err(libc::EINVAL);
    }
    let seed = request.seed as u8;
    let input = backing(request.len, seed, request.kind == 1).map_err(|e| e.raw_os_error().unwrap_or(libc::EIO))?;
    let counter = Arc::new(ArenaCounter::new());
    let storage = LinkStorage::new().with_arena_counter(counter.clone());
    let data = &input[usize::from(request.kind == 2)..];
    let bytes = mapped_binary_object(&storage, Path::new("resource.bin"), data).ok_or(libc::ENOTSUP)?;
    let (object, len) = (bytes.as_ptr(), bytes.len());
    let offset = len - input.len();
    assert!(offset != 0 && offset.is_multiple_of(4096));
    let before = counter.total();
    let scratch = storage.with_arena(|arena| {
        let buf = arena.alloc(SCRATCH);
        assert_eq!(buf.as_ptr().addr() % 8, 0);
        assert!(buf.iter().all(|v| *v == 0));
        buf.fill(seed);
        buf.as_ptr()
    });
    assert_eq!(counter.total() - before, SCRATCH);
    eprintln!("owner {:p} {object:p} {scratch:p} {len} {} {offset}", input.as_ptr(), input.len());
    // Storage owns both retained ranges. Moving this owner does not move
    // their allocations. The independent file view is live until drop.
    Ok(Images { _storage: storage, input, object, len, scratch })
}

impl Images {
    fn view(&self, which: u8) -> &[u8] {
        match which {
            0 => &self.input,
            // SAFETY: retained, initialized and immutable while we hold &self.
            1 => unsafe { std::slice::from_raw_parts(self.object, self.len) },
            2 => unsafe { std::slice::from_raw_parts(self.scratch, SCRATCH) },
            _ => &[],
        }
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn object_open(request: Request) -> *mut Owner {
    Box::into_raw(Box::new(Owner { result: create(request) }))
}

// The bridge is the sole caller. It supplies live pointers and retains
// ownership for the duration of every use, including returned borrows.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn object_status(p: *const Owner) -> i32 {
    unsafe { &*p }.result.as_ref().err().copied().unwrap_or(0)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn object_start(p: *const Owner, which: u8) -> *const u8 {
    unsafe { &*p }.result.as_ref().map_or(&[][..], |x| x.view(which)).as_ptr()
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn object_len(p: *const Owner, which: u8) -> usize {
    unsafe { &*p }.result.as_ref().map_or(0, |x| x.view(which).len())
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn object_advise(p: *mut Owner) -> i32 {
    let live = match unsafe { &mut *p }.result.as_mut() {
        Ok(x) => x,
        Err(e) => return *e,
    };
    // SAFETY: only the page-aligned alias of read-only shared file data,
    // never the anonymous ELF headers. No existing borrow or writer.
    let off = live.len - live.input.len();
    if unsafe { libc::madvise(live.object.add(off).cast_mut().cast(), live.input.len(), libc::MADV_DONTNEED) } == 0 {
        0
    } else {
        io::Error::last_os_error().raw_os_error().unwrap_or(libc::EIO)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn object_drop(p: *mut Owner) {
    drop(unsafe { Box::from_raw(p) });
    eprintln!("allocations {} {} {}", ALLOCS.load(Relaxed), REALLOCS.load(Relaxed), FREES.load(Relaxed));
}
