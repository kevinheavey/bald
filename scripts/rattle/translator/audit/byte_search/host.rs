//! Cargo half of the test host. Keep ownership and cleanup on this side of
//! the C ABI. The runner appends the original GNU archive serial reader.
use bald_input_cache_state::CacheHandles;
use bald_input_load::{InputContext, mmap_host_input};
use bald_input_storage::LinkStorage;
use bald_par::Par;
use bald_test_support_base::guard_pages::GuardedPages;
use std::cell::Cell;
use std::ffi::c_void;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::Path;
use std::{fs, ptr, slice};

const SIZES: [usize; 10] = [0, 1, 4095, 4096, 4097, 65535, 65536, 65537, (1 << 20) + 31, (4 << 20) + 7];

struct Host {
    storage: LinkStorage,
    guards: GuardedPages,
    // The directory and its stable files outlive the mappings.
    dir: tempfile::TempDir,
    address: Cell<usize>,
    failed: Cell<bool>,
}

#[repr(C)]
pub struct View {
    data: *const u8,
    len: usize,
}

impl From<&[u8]> for View {
    fn from(bytes: &[u8]) -> Self {
        Self { data: bytes.as_ptr(), len: bytes.len() }
    }
}

impl Host {
    fn new() -> Self {
        let dir = tempfile::tempdir().unwrap();
        for (index, size) in SIZES.into_iter().enumerate() {
            let mut bytes: Vec<u8> = (0..size).map(|i| ((i * 113 + i / 37) % 254) as u8).collect();
            if let Some(last) = bytes.last_mut() {
                *last = 254;
            }
            fs::write(dir.path().join(index.to_string()), bytes).unwrap();
        }
        Self {
            storage: LinkStorage::new(),
            guards: GuardedPages::new(1),
            dir,
            address: Cell::new(0),
            failed: Cell::new(false),
        }
    }

    fn input<'a>(par: &Par, storage: &'a LinkStorage, dir: &Path, index: usize) -> &'a [u8] {
        let Some(&size) = SIZES.get(index) else { return &[] };
        let context = InputContext::new(storage, CacheHandles::new(None).recorder(), false, false, None);
        let path = dir.join(index.to_string());
        assert!(mmap_host_input(par, &context, &dir.join("absent")).is_err());
        let bytes = mmap_host_input(par, &context, &path).unwrap();
        assert_eq!(bytes.len(), size);
        let maps = mappings(&path);
        // For unknown lengths this production entry point stages up to 4 KiB.
        // Larger files take map_large, sharing a generation from 64 KiB.
        if size > 4096 {
            let [(lo, hi, readonly)] = maps.as_slice() else { panic!("expected one mapping, got {maps:?}") };
            assert!(*readonly);
            assert_eq!(bytes.as_ptr() as usize, *lo);
            assert!(size <= hi - lo);
        } else {
            assert!(maps.is_empty());
        }
        if size >= 65536 {
            let same = mmap_host_input(par, &context, &path).unwrap();
            assert!(ptr::eq(bytes, same));
            assert_eq!(mappings(&path), maps);
        }
        bytes
    }

    fn guard(&mut self, len: usize, right: bool, mode: u8) -> &[u8] {
        let page = self.guards.bytes();
        if len > page.len() {
            return &[];
        }
        let start = if right { page.len() - len } else { 0 };
        let slice = &mut page[start..start + len];
        slice.fill(255);
        if mode > 0 && len > 0 {
            slice[len - 1] = 0;
            if mode > 1 {
                slice[0] = 0;
            }
        }
        slice
    }

    fn finish(self) -> bool {
        let Self { storage, guards, dir, failed, .. } = self;
        drop(guards);
        drop(storage);
        for i in 0..SIZES.len() {
            assert!(mappings(&dir.path().join(i.to_string())).is_empty(), "mapping survived LinkStorage");
        }
        !failed.get()
    }
}

fn mappings(path: &Path) -> Vec<(usize, usize, bool)> {
    let path = path.canonicalize().unwrap();
    let path = path.to_str().unwrap();
    fs::read_to_string("/proc/self/maps")
        .unwrap()
        .lines()
        .filter(|line| line.strip_suffix(path).is_some_and(|prefix| prefix.ends_with(' ')))
        .map(|line| {
            let mut columns = line.split_whitespace();
            let (lo, hi) = columns.next().unwrap().split_once('-').unwrap();
            let access = columns.next().unwrap();
            (usize::from_str_radix(lo, 16).unwrap(), usize::from_str_radix(hi, 16).unwrap(), access.starts_with("r--"))
        })
        .collect()
}

#[unsafe(no_mangle)]
pub extern "C" fn inputs_new() -> *mut c_void {
    catch_unwind(|| Box::into_raw(Box::new(Host::new())).cast()).unwrap_or(ptr::null_mut())
}

/// # Safety
/// The pointer denotes a live, shared Host. The result borrows from it.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn inputs_file(ptr: *const c_void, index: usize) -> View {
    let host = unsafe { &*ptr.cast::<Host>() };
    // The link stays on this thread. A non-Sync Host is never captured by a
    // Send closure. Only the storage and path are needed while entering Bald.
    let result = catch_unwind(AssertUnwindSafe(|| {
        let storage = &host.storage;
        let dir = host.dir.path();
        #[expect(clippy::disallowed_methods, reason = "entry point for one Rattle file-loading test")]
        let bytes = Par::enter(|par| Host::input(par, storage, dir, index));
        host.address.set(bytes.as_ptr() as usize);
        View::from(bytes)
    }));
    result.unwrap_or_else(|_| {
        host.failed.set(true);
        View::from(&[][..])
    })
}

/// # Safety
/// The pointer denotes a live Host, with no other mutable borrow.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn inputs_address(ptr: *const c_void) -> usize {
    unsafe { &*ptr.cast::<Host>() }.address.get()
}

/// # Safety
/// The pointer denotes an exclusively borrowed Host for the duration of the view.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn inputs_guard(ptr: *mut c_void, len: usize, right: bool, mode: u8) -> View {
    let host = unsafe { &mut *ptr.cast::<Host>() };
    catch_unwind(AssertUnwindSafe(|| host.guard(len, right, mode).into())).unwrap_or_else(|_| {
        host.failed.set(true);
        View::from(&[][..])
    })
}

/// # Safety
/// The caller transfers the sole live handle with no outstanding borrows.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn inputs_finish(ptr: *mut c_void) -> bool {
    let host = unsafe { Box::from_raw(ptr.cast::<Host>()) };
    catch_unwind(AssertUnwindSafe(|| host.finish())).unwrap_or(false)
}

/// # Safety
/// The three read-only ranges are valid for the duration of the call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn inputs_check(
    data: *const u8,
    len: usize,
    searches: *const usize,
    count: usize,
    fields: *const usize,
    words: usize,
    capacity: usize,
) -> bool {
    let bytes = unsafe { slice::from_raw_parts(data, len) };
    let got = unsafe { slice::from_raw_parts(searches, count) };
    let output = unsafe { slice::from_raw_parts(fields, words) };
    catch_unwind(|| {
        assert!(matches!(count, 1 | 256));
        // The alignment cases deliberately over-reserve by up to four
        // entries on empty/short slices. Bound the fixture's allocation.
        assert!(capacity <= len.saturating_add(4));
        for (needle, actual) in got.iter().copied().enumerate() {
            let expected = bytes.iter().position(|&byte| byte == needle as u8);
            assert_eq!(bald_byte_search::find(needle as u8, bytes), expected);
            assert_eq!(actual, expected.unwrap_or(bytes.len()));
        }
        let expected = serial(bytes, capacity);
        assert_eq!(words, 2 * expected.len());
        let mut start = 0;
        for (i, name) in expected.iter().enumerate() {
            let end = start + bytes[start..].iter().position(|&b| b == 0).unwrap();
            assert!(ptr::eq(*name, &bytes[start..end]));
            assert_eq!(output[2 * i], name.as_ptr() as usize);
            assert_eq!(output[2 * i + 1], name.len());
            start = end + 1;
        }
        assert!(!bytes[start..].contains(&0));
    })
    .is_ok()
}
