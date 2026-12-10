//! MinGW-w64 findfirst/findnext ABI variants and directory streams.
#![no_std]
#![allow(dead_code, unused_imports, unused_macros)]

mod runtime;

use core::ffi::{CStr, c_char};
use runtime::{Handle, check};

#[repr(C)]
struct Find<S, T, C> {
    attributes: u32,
    times: [T; 3],
    size: S,
    name: [C; 260],
}

#[repr(C)]
struct Dirent<C> {
    inode: i32,
    record_len: u16,
    name_len: u16,
    name: [C; 260],
}

unsafe extern "C" {
    fn _errno() -> *mut i32;
    fn _findclose(search: isize) -> i32;
    fn opendir(name: *const c_char) -> Handle;
    fn readdir(dir: Handle) -> *const Dirent<u8>;
    fn closedir(dir: Handle) -> i32;
    fn _wopendir(name: *const u16) -> Handle;
    fn _wreaddir(dir: Handle) -> *const Dirent<u16>;
    fn _wclosedir(dir: Handle) -> i32;
}

fn narrow_bit(name: &[u8; 260]) -> u32 {
    let name = unsafe { CStr::from_ptr(name.as_ptr().cast()) };
    match name.to_bytes() {
        b"alpha" => 1,
        b"beta" => 2,
        b"." | b".." => 0,
        _ => {
            check(false);
            0
        }
    }
}

fn wide_bit(name: &[u16; 260]) -> u32 {
    if name.starts_with(&[97, 108, 112, 104, 97, 0]) {
        return 1;
    }
    if name.starts_with(&[98, 101, 116, 97, 0]) {
        return 2;
    }
    check(name.starts_with(&[46, 0]) || name.starts_with(&[46, 46, 0]));
    0
}

fn seen(mask: &mut u32, found: u32) {
    check(*mask & found == 0);
    *mask |= found;
}

macro_rules! search {
    ($first:literal, $next:literal, $size:ty, $time:ty, $char:ty, $pattern:expr, $bit:ident) => {{
        unsafe extern "C" {
            #[link_name = $first]
            fn first(path: *const $char, result: *mut Find<$size, $time, $char>) -> isize;
            #[link_name = $next]
            fn next(handle: isize, result: *mut Find<$size, $time, $char>) -> i32;
        }
        let mut data = Find { attributes: 0, times: [0; 3], size: 0, name: [0; 260] };
        let handle = unsafe { first($pattern, &mut data) };
        check(handle != -1);
        let mut mask = 0;
        loop {
            let found = $bit(&data.name);
            seen(&mut mask, found);
            if found != 0 {
                check(data.size == if found == 1 { 1 } else { 2 });
            }
            if unsafe { next(handle, &mut data) } != 0 {
                break;
            }
        }
        check(unsafe { *_errno() } == 2); // ENOENT
        check(unsafe { _findclose(handle) } == 0 && mask == 3);
    }};
}

#[cfg(find_first)]
fn test() {
    let pattern = b"scan\\*\0".as_ptr();
    search!("_findfirst32", "_findnext32", u32, i32, u8, pattern, narrow_bit);
    if !cfg!(wine_ucrt) {
        search!("_findfirst32i64", "_findnext32i64", i64, i32, u8, pattern, narrow_bit);
    }
    search!("_findfirst64i32", "_findnext64i32", u32, i64, u8, pattern, narrow_bit);
    search!("_findfirst64", "_findnext64", i64, i64, u8, pattern, narrow_bit);
    // On Win64 the two unqualified API names are aliases of the 64-bit
    // timestamp functions; both storage layouts are exercised above.

    let wide = [115, 99, 97, 110, 92, 42, 0];
    let p = wide.as_ptr();
    search!("_wfindfirst32", "_wfindnext32", u32, i32, u16, p, wide_bit);
    if !cfg!(wine_ucrt) {
        search!("_wfindfirst32i64", "_wfindnext32i64", i64, i32, u16, p, wide_bit);
    }
    search!("_wfindfirst64i32", "_wfindnext64i32", u32, i64, u16, p, wide_bit);
    search!("_wfindfirst64", "_wfindnext64", i64, i64, u16, p, wide_bit);
}

#[cfg(all(read_dir, not(wide)))]
fn test() {
    let dir = unsafe { opendir(c"scan".as_ptr()) };
    check(!dir.is_null());
    let mut mask = 0;
    loop {
        let entry = unsafe { readdir(dir).as_ref() };
        let Some(entry) = entry else { break };
        seen(&mut mask, narrow_bit(&entry.name));
    }
    check(unsafe { closedir(dir) } == 0 && mask == 3);
}

#[cfg(all(read_dir, wide))]
fn test() {
    let dir = unsafe { _wopendir([115, 99, 97, 110, 0u16].as_ptr()) };
    check(!dir.is_null());
    let mut mask = 0;
    loop {
        let entry = unsafe { _wreaddir(dir).as_ref() };
        let Some(entry) = entry else { break };
        seen(&mut mask, wide_bit(&entry.name));
    }
    check(unsafe { _wclosedir(dir) } == 0 && mask == 3);
}

#[unsafe(no_mangle)]
extern "C" fn main() -> i32 {
    test();
    0
}
