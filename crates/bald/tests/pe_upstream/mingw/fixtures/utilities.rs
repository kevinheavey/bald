//! MinGW-w64 allocation, tree, assertion, and function-pointer fixtures.
#![no_std]
#![allow(dead_code, unused_imports)]

mod runtime;

use core::ffi::{CStr, c_char, c_void};
use core::ptr::null_mut;
use core::sync::atomic::{AtomicI32, AtomicPtr, AtomicU32, Ordering::SeqCst};
use runtime::check;

type Compare = extern "C" fn(*const c_void, *const c_void) -> i32;

unsafe extern "C" {
    fn exit(status: i32) -> !;
    fn __sys_errlist() -> *const *const c_char;
    fn _set_error_mode(mode: i32) -> i32;
    fn _setmode(fd: i32, mode: i32) -> i32;
    fn _assert(expression: *const c_char, file: *const c_char, line: u32) -> !;
    fn _wassert(expression: *const u16, file: *const u16, line: u32) -> !;
    fn tsearch(key: *const c_void, root: *mut *mut c_void, cmp: Compare) -> *mut c_void;
    fn tfind(key: *const c_void, root: *mut *mut c_void, cmp: Compare) -> *mut c_void;
    fn tdelete(key: *const c_void, root: *mut *mut c_void, cmp: Compare) -> *mut c_void;
    fn tdestroy(root: *mut c_void, free: extern "C" fn(*mut c_void));
    fn twalk(root: *const c_void, visit: extern "C" fn(*const c_void, i32, i32));
    fn strcmp(a: *const c_char, b: *const c_char) -> i32;
    fn malloc(size: usize) -> *mut u8;
    fn _recalloc(ptr: *mut u8, count: usize, size: usize) -> *mut u8;
    fn _msize(ptr: *mut u8) -> usize;
    fn free(ptr: *mut u8);
    fn _aligned_malloc(size: usize, alignment: usize) -> *mut u8;
    fn _aligned_realloc(ptr: *mut u8, size: usize, align: usize) -> *mut u8;
    fn _aligned_recalloc(ptr: *mut u8, count: usize, size: usize, align: usize) -> *mut u8;
    fn _aligned_offset_malloc(size: usize, align: usize, offset: usize) -> *mut u8;
    fn _aligned_offset_realloc(ptr: *mut u8, size: usize, align: usize, offset: usize) -> *mut u8;
    fn _aligned_offset_recalloc(ptr: *mut u8, count: usize, size: usize, align: usize, offset: usize) -> *mut u8;
    fn _aligned_msize(ptr: *mut u8, align: usize, offset: usize) -> usize;
    fn _aligned_free(ptr: *mut u8);
}

#[cfg(exit_ptr)]
#[used]
static EXIT_POINTER: Option<unsafe extern "C" fn(i32) -> !> = Some(exit);

#[cfg(exit_ptr)]
fn testcase() {
    // Force a load through the linked address rather than letting the
    // optimizer turn the initialized function pointer into a direct call.
    let Some(exit) = (unsafe { core::ptr::read_volatile(&raw const EXIT_POINTER) }) else {
        runtime::terminate(1);
    };
    unsafe { exit(0) }
}

#[cfg(sys_errlist)]
fn testcase() {
    let table = unsafe { __sys_errlist() };
    check(!table.is_null());
    let first = unsafe { *table };
    check(!first.is_null() && unsafe { *first } != 0);
}

const fn widen<const N: usize>(bytes: &[u8; N]) -> [u16; N] {
    let mut chars = [0; N];
    let mut index = 0;
    while index < N {
        chars[index] = bytes[index] as u16;
        index += 1;
    }
    chars
}

#[cfg(assertion)]
fn testcase() {
    unsafe {
        _set_error_mode(1); // _OUT_TO_STDERR
        if cfg!(wide) {
            check(_setmode(2, 0x40000) != -1); // _O_U8TEXT
            _wassert(widen(b"0\0").as_ptr(), widen(b"crt-probe\0").as_ptr(), 42)
        } else {
            _assert(c"0".as_ptr(), c"crt-probe".as_ptr(), 42)
        }
    }
}

static VISITED: AtomicU32 = AtomicU32::new(0);

extern "C" fn compare(a: *const c_void, b: *const c_void) -> i32 {
    unsafe { strcmp(a.cast(), b.cast()) }
}

extern "C" fn any(_: *const c_void, _: *const c_void) -> i32 {
    0
}

extern "C" fn visit(_: *const c_void, order: i32, _: i32) {
    if matches!(order, 1 | 3) {
        // postorder or leaf
        VISITED.fetch_add(1, SeqCst);
    }
}

extern "C" fn no_free(_: *mut c_void) {}

fn visit_count(root: *const c_void, expected: u32) {
    VISITED.store(0, SeqCst);
    unsafe { twalk(root, visit) };
    check(VISITED.load(SeqCst) == expected);
}

#[cfg(tree)]
fn testcase() {
    let mut root = null_mut();
    for (kind, keys) in
        [[c"aaa", c"bbb", c"ccc"], [c"ddd", c"eee", c"fff"], [c"ggg", c"hhh", c"iii"]].into_iter().enumerate()
    {
        for key in keys {
            check(!unsafe { tsearch(key.as_ptr().cast(), &mut root, compare) }.is_null());
        }
        visit_count(root, 3);
        unsafe {
            match kind {
                0 => loop {
                    let found = tfind(null_mut(), &mut root, any);
                    if found.is_null() {
                        break;
                    }
                    tdelete(*found.cast::<*const c_void>(), &mut root, compare);
                },
                1 => while !tdelete(null_mut(), &mut root, any).is_null() {},
                _ => {
                    tdestroy(root, no_free);
                    root = null_mut();
                }
            }
        }
        visit_count(root, 0);
    }
}

#[track_caller]
fn bytes(ptr: *mut u8, count: usize, value: u8) {
    check(!ptr.is_null());
    check(unsafe { core::slice::from_raw_parts(ptr, count) }.iter().all(|&byte| byte == value));
}

fn aligned(ptr: *mut u8, size: usize, offset: usize) {
    check(!ptr.is_null() && (ptr as usize + offset) % 128 == 0);
    let reported = unsafe { _aligned_msize(ptr, 128, offset) };
    if !cfg!(legacy_wine) {
        check(reported == size);
    }
}

#[cfg(alloc)]
fn testcase() {
    unsafe {
        let small = malloc(231);
        check(!small.is_null() && _msize(small) == 231);
        free(small);

        let mut data = malloc(1000);
        check(!data.is_null() && _msize(data) == 1000);
        data.write_bytes(1, 1000);
        data = _recalloc(data, 100, 1);
        check(!data.is_null() && _msize(data) == 100);
        data = _recalloc(data, 200, 1);
        check(!data.is_null() && _msize(data) == 200);
        bytes(data, 100, 1);
        bytes(data.add(100), 100, 0);
        free(data);

        let mut data = _aligned_malloc(100, 128);
        aligned(data, 100, 0);
        data.write_bytes(1, 100);
        data = _aligned_realloc(data, 2000, 128);
        aligned(data, 2000, 0);
        bytes(data, 100, 1);
        data.write_bytes(2, 2000);
        data = _aligned_realloc(data, 10, 128);
        aligned(data, 10, 0);
        // The legacy Wine allocator keeps any slack reported by msize
        // and zeros only bytes beyond that allocation.
        let zero_from = if cfg!(legacy_wine) { _aligned_msize(data, 128, 0).clamp(10, 20) } else { 10 };
        data = _aligned_recalloc(data, 20, 1, 128);
        aligned(data, 20, 0);
        bytes(data, 10, 2);
        bytes(data.add(zero_from), 20 - zero_from, 0);
        data = _aligned_recalloc(data, 3, 2, 128);
        bytes(data, 6, 2);
        check(data as usize % 128 == 0);
        _aligned_free(data);

        let mut offset = _aligned_offset_malloc(300, 128, 7);
        aligned(offset, 300, 7);
        offset = _aligned_offset_realloc(offset, 3000, 128, 7);
        aligned(offset, 3000, 7);
        offset.write_bytes(1, 3000);
        offset = _aligned_offset_recalloc(offset, 100, 1, 128, 7);
        aligned(offset, 100, 7);
        offset.write_bytes(2, 100);
        let zero_from = if cfg!(legacy_wine) { _aligned_msize(offset, 128, 7).clamp(100, 110) } else { 100 };
        offset = _aligned_offset_recalloc(offset, 110, 1, 128, 7);
        aligned(offset, 110, 7);
        bytes(offset, 100, 2);
        bytes(offset.add(zero_from), 110 - zero_from, 0);
        _aligned_free(offset);
    }
}

#[cfg(interlocked)]
fn testcase() {
    let value = AtomicI32::new(0);
    check(value.fetch_add(1, SeqCst) + 1 == 1);
    check(value.load(SeqCst) == 1 && value.fetch_add(1, SeqCst) + 1 == 2);
    check(value.fetch_sub(1, SeqCst) - 1 == 1);
    check(value.load(SeqCst) == 1 && value.fetch_sub(1, SeqCst) - 1 == 0);
    value.store(10, SeqCst);
    check(value.swap(20, SeqCst) == 10 && value.load(SeqCst) == 20);
    value.store(100, SeqCst);
    check(value.fetch_add(50, SeqCst) == 100 && value.load(SeqCst) == 150);
    value.store(42, SeqCst);
    check(value.compare_exchange(42, 99, SeqCst, SeqCst) == Ok(42));
    check(value.compare_exchange(50, 0, SeqCst, SeqCst) == Err(99));
    check(value.load(SeqCst) == 99);

    let pointer = AtomicPtr::new(1usize as *mut u8);
    check(pointer.compare_exchange(1usize as *mut u8, 2usize as *mut u8, SeqCst, SeqCst) == Ok(1usize as *mut u8));
    check(pointer.load(SeqCst) as usize == 2);
    pointer.store(5usize as *mut u8, SeqCst);
    check(pointer.compare_exchange(8usize as *mut u8, 9usize as *mut u8, SeqCst, SeqCst) == Err(5usize as *mut u8));
    check(pointer.load(SeqCst) as usize == 5);
    pointer.store(10usize as *mut u8, SeqCst);
    check(pointer.swap(20usize as *mut u8, SeqCst) as usize == 10 && pointer.load(SeqCst) as usize == 20);
}

#[unsafe(no_mangle)]
extern "C" fn main() -> i32 {
    testcase();
    0
}

#[cfg(ivma)]
#[repr(C)]
struct First(i32);

#[cfg(ivma)]
#[repr(C)]
struct Second(i32);

#[cfg(ivma)]
extern "C" fn null_pointer() -> *mut Second {
    null_mut()
}

#[cfg(ivma)]
fn testcase() {
    let function = core::hint::black_box(null_pointer as extern "C" fn() -> *mut Second);
    // Both results are untyped address-sized values in the C ABI.
    let retyped: extern "C" fn() -> *mut First = unsafe { core::mem::transmute(function) };
    check(retyped().is_null());
}

#[cfg(static_member)]
struct Foobar;

#[cfg(static_member)]
impl Foobar {
    const VALUE: f64 = 1.0;
}

// Give the addressable Rust constant the same Itanium symbol as the C++
// static member and keep both a constant and a loaded use.
#[cfg(static_member)]
#[unsafe(export_name = "_ZN6Foobar3varE")]
static FOOBAR: f64 = Foobar::VALUE;

#[cfg(static_member)]
fn testcase() {
    let address = &raw const FOOBAR;
    let loaded = unsafe { core::ptr::read_volatile(address) };
    check(loaded == Foobar::VALUE);
    check(loaded.to_le_bytes() == [0, 0, 0, 0, 0, 0, 0xf0, 0x3f]);
}
