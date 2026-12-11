//! MinGW-w64 large-file I/O and stream lifecycle tests.
#![no_std]
#![allow(dead_code, unused_imports)]

mod runtime;

use core::ffi::c_char;
use core::ptr::null_mut;
use runtime::{Handle, check};

const SET: i32 = 0;
const CUR: i32 = 1;
const BEGIN: u32 = 0;
const FOUR_GIB: i64 = 0x100000000;

unsafe extern "C" {
    fn tmpfile() -> Handle;
    fn tmpfile64() -> Handle;
    fn _rmtmp() -> i32;
    fn _chdir(path: *const c_char) -> i32;
    fn _fileno(stream: Handle) -> i32;
    fn _get_osfhandle(fd: i32) -> isize;
    fn _setmode(fd: i32, mode: i32) -> i32;
    fn _fseeki64(stream: Handle, offset: i64, origin: i32) -> i32;
    fn _ftelli64(stream: Handle) -> i64;
    fn _lseeki64(fd: i32, offset: i64, origin: i32) -> i64;
    fn _telli64(fd: i32) -> i64;
    fn _close(fd: i32) -> i32;
    fn _errno() -> *mut i32;
    fn open64(path: *const c_char, flags: i32, ...) -> i32;
    fn lseek64(fd: i32, offset: i64, origin: i32) -> i64;
    fn fseeko64(stream: Handle, offset: i64, origin: i32) -> i32;
    fn ftello64(stream: Handle) -> i64;
    fn fgetpos64(stream: Handle, position: *mut i64) -> i32;
    fn fsetpos64(stream: Handle, position: *const i64) -> i32;
    fn fopen(path: *const c_char, mode: *const c_char) -> Handle;
    fn fopen64(path: *const c_char, mode: *const c_char) -> Handle;
    fn freopen64(path: *const c_char, mode: *const c_char, stream: Handle) -> Handle;
    fn fclose(stream: Handle) -> i32;
    fn fflush(stream: Handle) -> i32;
    fn fputs(text: *const c_char, stream: Handle) -> i32;
    fn ferror(stream: Handle) -> i32;
    fn fread(buffer: *mut u8, size: usize, count: usize, stream: Handle) -> usize;
    fn __acrt_iob_func(index: u32) -> Handle;
}

unsafe extern "system" {
    fn SetFilePointerEx(file: Handle, distance: i64, position: *mut i64, method: u32) -> i32;
    fn ReadFile(file: Handle, buf: *mut u8, len: u32, read: *mut u32, overlapped: Handle) -> i32;
    fn WriteFile(file: Handle, buf: *const u8, len: u32, written: *mut u32, overlapped: Handle) -> i32;
    fn GetLastError() -> u32;
}

fn temp() -> Handle {
    let stream = unsafe { tmpfile() };
    check(!stream.is_null());
    stream
}

fn fd(stream: Handle) -> i32 {
    let fd = unsafe { _fileno(stream) };
    check(fd >= 0);
    fd
}

fn file_handle(stream: Handle) -> Handle {
    let handle = unsafe { _get_osfhandle(fd(stream)) };
    check(handle != -1);
    handle as Handle
}

fn no_space(result: i32) {
    if result != 0 && unsafe { *_errno() } == 28 {
        unsafe { runtime::ExitProcess(77) };
    }
    check(result == 0);
}

fn seek_winapi(file: Handle, offset: i64) {
    check(unsafe { SetFilePointerEx(file, offset, null_mut(), BEGIN) } != 0);
}

fn position_cases() -> [(i64, i32, i64); 6] {
    [
        (0x10, SET, 0x10),
        (0x7fff_ffff, CUR, 0x8000_000f),
        (0x9000_0000, SET, 0x9000_0000),
        (0xffff_ffff, CUR, 0x18fff_ffff),
        (FOUR_GIB, SET, FOUR_GIB),
        (FOUR_GIB, CUR, 2 * FOUR_GIB),
    ]
}

#[cfg(seek_tell)]
fn testcase() {
    let stream = temp();
    // The handle is independently reset, so the first CRT absolute seek
    // cannot accidentally satisfy an initially positioned test.
    seek_winapi(file_handle(stream), 0);
    for (offset, whence, expected) in position_cases() {
        check(unsafe { _fseeki64(stream, offset, whence) } == 0);
        check(unsafe { _ftelli64(stream) } == expected);
    }
    check(unsafe { fclose(stream) } == 0);
}

#[cfg(lseek)]
fn testcase() {
    let stream = temp();
    seek_winapi(file_handle(stream), 0);
    let fd = fd(stream);
    for (offset, whence, expected) in position_cases() {
        check(unsafe { _lseeki64(fd, offset, whence) } == expected);
        check(unsafe { _lseeki64(fd, 0, CUR) } == expected);
    }
    check(unsafe { fclose(stream) } == 0);
}

#[cfg(text_seek)]
fn testcase() {
    let stream = temp();
    let handle = file_handle(stream);
    check(unsafe { _setmode(fd(stream), 0x4000) } != -1); // _O_TEXT
    let locations = [
        (0x10, SET, 0x10, c"A\nA", *b"A\r\nA\0"),
        (0x7fff_ffff, CUR, 0x8000_0013, c"B\nB", *b"B\r\nB\0"),
        (0x9000_0000, SET, 0x9000_0000, c"C\nC", *b"C\r\nC\0"),
        (0xffff_ffff, CUR, 0x19000_0003, c"D\nD", *b"D\r\nD\0"),
        (FOUR_GIB, SET, FOUR_GIB, c"E\nE", *b"E\r\nE\0"),
        (FOUR_GIB, CUR, 2 * FOUR_GIB + 4, c"F\nF", *b"F\r\nF\0"),
        (3 * FOUR_GIB, SET, 3 * FOUR_GIB, c"_\n_", *b"_\r\n_\0"),
    ];
    for (offset, whence, _, text, _) in locations {
        no_space(unsafe { _fseeki64(stream, offset, whence) });
        let written = unsafe { fputs(text.as_ptr(), stream) };
        if written < 0 {
            no_space(written);
        }
    }
    no_space(unsafe { fflush(stream) });
    let mut bytes = [1u8; 5];
    let mut count = 0;
    seek_winapi(handle, 0);
    check(unsafe { ReadFile(handle, bytes.as_mut_ptr(), 5, &mut count, null_mut()) } != 0);
    check(count == 5 && bytes == [0; 5]);
    for (_, _, position, _, expected) in locations {
        seek_winapi(handle, position);
        count = 0;
        bytes = [0; 5];
        check(unsafe { ReadFile(handle, bytes.as_mut_ptr(), 5, &mut count, null_mut()) } != 0);
        check(count == if position == 3 * FOUR_GIB { 4 } else { 5 });
        check(bytes == expected);
    }
    check(unsafe { fclose(stream) } == 0);
}

#[cfg(seeko)]
fn testcase() {
    let stream = unsafe { fopen(c"seek-file".as_ptr(), c"w+b".as_ptr()) };
    check(!stream.is_null());
    let handle = file_handle(stream);
    seek_winapi(handle, FOUR_GIB);
    let payload = b"TESTVECTORSTRING";
    let mut written = 0;
    if unsafe { WriteFile(handle, payload.as_ptr(), payload.len() as u32, &mut written, null_mut()) } == 0 {
        if unsafe { GetLastError() } == 112 {
            unsafe { runtime::ExitProcess(77) };
        }
        check(false);
    }
    check(written as usize == payload.len());
    check(unsafe { fclose(stream) } == 0);
    let stream = unsafe { fopen(c"seek-file".as_ptr(), c"r+bc".as_ptr()) };
    check(!stream.is_null());
    check(unsafe { fseeko64(stream, FOUR_GIB, SET) } == 0);
    let mut actual = [0; 16];
    check(unsafe { fread(actual.as_mut_ptr(), 1, actual.len(), stream) } == actual.len() && actual == *payload);
    check(unsafe { fclose(stream) } == 0);
}

#[cfg(lfs)]
fn testcase() {
    let path = c"fixture.txt".as_ptr();
    let stream = unsafe { fopen64(path, c"rb".as_ptr()) };
    check(!stream.is_null());
    let mut position = -1;
    unsafe {
        check(ftello64(stream) == 0 && _ftelli64(stream) == 0);
        check(fgetpos64(stream, &mut position) == 0 && position == 0);
        check(fseeko64(stream, 1, CUR) == 0 && _fseeki64(stream, 1, CUR) == 0);
        check(_ftelli64(stream) == 2);
        check(fsetpos64(stream, &position) == 0 && ftello64(stream) == 0);
        let reopened = freopen64(path, c"rb".as_ptr(), stream);
        check(!reopened.is_null() && fclose(reopened) == 0);
        let tmp = tmpfile64();
        check(!tmp.is_null() && fclose(tmp) == 0);
        let descriptor = open64(path, 0x8000); // _O_BINARY
        check(descriptor >= 0);
        check(lseek64(descriptor, 2, CUR) == 2);
        check(_lseeki64(descriptor, 1, CUR) == 3 && _telli64(descriptor) == 3);
        check(_close(descriptor) == 0);
    }
}

#[cfg(temporary)]
fn testcase() {
    unsafe {
        if _chdir(c"C:\\Windows\\".as_ptr()) != 0 {
            _chdir(c"C:\\".as_ptr());
        }
        let stream = temp();
        check(fputs(c"test".as_ptr(), stream) >= 0 && fflush(stream) == 0);
        check(_rmtmp() == 1);
    }
}

#[cfg(stderr_buffering)]
fn testcase() {
    unsafe {
        let err = __acrt_iob_func(2);
        check(fputs(c"hello world!\n".as_ptr(), err) >= 0 && ferror(err) == 0);
    }
    runtime::terminate(0);
}

#[unsafe(no_mangle)]
extern "C" fn main() -> i32 {
    testcase();
    0
}
