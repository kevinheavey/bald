//! The MinGW-w64 snprintf, wide printf, TCHAR and NT-string format fixtures.
#![no_std]
#![allow(dead_code, unused_imports)]

mod runtime;

use core::ffi::c_char;
use core::ptr::null;
use runtime::check;

unsafe extern "C" {
    #[cfg_attr(ansi, link_name = "__mingw_snprintf")]
    #[cfg_attr(legacy, link_name = "__ms_snprintf")]
    #[cfg_attr(not(any(ansi, legacy)), link_name = "snprintf")]
    fn narrow(buf: *mut u8, size: usize, format: *const c_char, ...) -> i32;
    #[cfg_attr(ansi, link_name = "__mingw_snwprintf")]
    #[cfg_attr(not(ansi), link_name = "snwprintf")]
    fn wide_snprintf(buf: *mut u16, size: usize, format: *const u16, ...) -> i32;
    #[cfg_attr(ansi, link_name = "__mingw_swprintf")]
    #[cfg_attr(not(ansi), link_name = "swprintf")]
    fn wide_swprintf(buf: *mut u16, size: usize, format: *const u16, ...) -> i32;
    fn sprintf(buf: *mut u8, format: *const c_char, ...) -> i32;
    fn _swprintf(buf: *mut u16, format: *const u16, ...) -> i32;
    fn vsscanf(input: *const c_char, format: *const c_char, args: *const *mut u8) -> i32;
}

const fn wide<const N: usize>(bytes: &[u8; N]) -> [u16; N] {
    let mut units = [0; N];
    let mut index = 0;
    while index < N {
        units[index] = bytes[index] as u16;
        index += 1;
    }
    units
}

#[cfg(snprintf)]
fn testcase() {
    let mut buffer = *b"XXXXXXXXXX\0";
    let ret = unsafe { narrow(buffer.as_mut_ptr(), 3, c"%s".as_ptr(), c"AAA".as_ptr()) };
    check(ret == 3 && buffer == *b"AA\0XXXXXXX\0");
}

#[cfg(any(snwprintf, swprintf))]
fn testcase() {
    let mut buffer = wide(b"XXXXXXXXXX\0");
    let call = if cfg!(snwprintf) { wide_snprintf } else { wide_swprintf };
    let ret = unsafe { call(buffer.as_mut_ptr(), 3, wide(b"%ls\0").as_ptr(), wide(b"AAA\0").as_ptr()) };
    check(if cfg!(snwprintf) { ret == 3 } else { ret < 0 });
    check(buffer == wide(b"AA\0XXXXXXX\0"));

    if cfg!(swprintf) {
        let mut exact = wide(b"XXXXXXXXXXXXXXX\0");
        let fmt = wide(b".%8x\0");
        let ret = unsafe { wide_swprintf(exact.as_mut_ptr(), 10, fmt.as_ptr(), 0xd8c7bc89u32) };
        check(ret == 9 && exact == wide(b".d8c7bc89\0XXXXX\0"));
        check(unsafe { wide_swprintf(exact.as_mut_ptr(), 9, fmt.as_ptr(), 0xd8c7bc89u32) } < 0);
    }
}

#[cfg(stprintf_a)]
fn testcase() {
    let mut buf = [b'X'; 10];
    let ret = unsafe {
        sprintf(buf.as_mut_ptr(), c"%sBB%hs%ls".as_ptr(), c"AA".as_ptr(), c"CC".as_ptr(), wide(b"DD\0").as_ptr())
    };
    check(ret == 8 && buf == *b"AABBCCDD\0X");
}

#[cfg(stprintf_u)]
fn testcase() {
    let mut buf = [b'X' as u16; 10];
    let ret = unsafe {
        _swprintf(
            buf.as_mut_ptr(),
            wide(b"%sBB%hs%ls\0").as_ptr(),
            wide(b"AA\0").as_ptr(),
            c"CC".as_ptr(),
            wide(b"DD\0").as_ptr(),
        )
    };
    check(ret == 8 && buf == wide(b"AABBCCDD\0X"));
}

#[cfg(format_z)]
#[repr(C)]
struct NtString<T> {
    len: u16,
    capacity: u16,
    buffer: *const T,
}

#[cfg(format_z)]
impl<T> NtString<T> {
    fn new(buffer: &[T]) -> Self {
        let len = core::mem::size_of_val(buffer) as u16;
        Self { len, capacity: len, buffer: buffer.as_ptr() }
    }

    fn empty() -> Self {
        Self { len: 0, capacity: 0, buffer: null() }
    }
}

#[cfg(format_z)]
fn testcase() {
    let as0 = NtString::new(b"TEST\0XYZA");
    let as1 = NtString::new(b"TEST");
    let ws0_data = wide(b"TEST\0XYZA");
    let ws1_data = wide(b"TEST");
    let ws0 = NtString::new(&ws0_data);
    let ws1 = NtString::new(&ws1_data);
    let anull = NtString::<u8>::empty();
    let wnull = NtString::<u16>::empty();
    if cfg!(legacy_wine) {
        // Wine's legacy native formatter rejects %lZ. The %Z and %hZ
        // legacy string cases still exercise the selected CRT.
        let mut bytes = [0xff; 20];
        let count =
            unsafe { narrow(bytes.as_mut_ptr(), bytes.len(), c"%Z\n%hZ\n".as_ptr(), &raw const as0, &raw const as0) };
        check(count == 18 && bytes == *b"TEST\0XYZA\nTEST\0XYZA\n\0\xff");
        return;
    }
    let mut abuf = [0xff; 70];
    let z = if cfg!(any(ansi, ucrt)) { (&raw const ws0).cast::<()>() } else { (&raw const as0).cast::<()>() };
    let ret = unsafe {
        narrow(
            abuf.as_mut_ptr(),
            abuf.len(),
            c"%Z\n%hZ\n%lZ\n%wZ\n%hZ\n%hZ\n%wZ\n%wZ\n".as_ptr(),
            z,
            &raw const as0,
            z,
            &raw const ws0,
            &raw const anull,
            null::<()>(),
            &raw const wnull,
            null::<()>(),
        )
    };
    check(
        ret == 68 && abuf == *b"TEST\0XYZA\nTEST\0XYZA\nTEST\0XYZA\nTEST\0XYZA\n(null)\n(null)\n(null)\n(null)\n\0\xff",
    );

    let mut abuf2 = [0xff; 45];
    let ret = unsafe {
        narrow(
            abuf2.as_mut_ptr(),
            abuf2.len(),
            c"%hZ\n%wZ\n%hZ\n%hZ\n%wZ\n%wZ\n".as_ptr(),
            &raw const as1,
            &raw const ws0,
            &raw const anull,
            null::<()>(),
            &raw const wnull,
            null::<()>(),
        )
    };
    check(ret == 43 && abuf2 == *b"TEST\nTEST\0XYZA\n(null)\n(null)\n(null)\n(null)\n\0\xff");

    let mut wbuf = [0xffff; 55];
    let lz = if cfg!(any(ansi, ucrt)) { (&raw const ws1).cast::<()>() } else { (&raw const as1).cast::<()>() };
    let ret = unsafe {
        wide_swprintf(
            wbuf.as_mut_ptr(),
            wbuf.len(),
            wide(b"%Z\n%hZ\n%lZ\n%wZ\n%hZ\n%hZ\n%wZ\n%wZ\n\0").as_ptr(),
            &raw const as1,
            &raw const as1,
            lz,
            &raw const ws0,
            &raw const anull,
            null::<()>(),
            &raw const wnull,
            null::<()>(),
        )
    };
    let mut expected = wide(b"TEST\nTEST\nTEST\nTEST\0XYZA\n(null)\n(null)\n(null)\n(null)\n\0\0");
    expected[54] = 0xffff;
    check(ret == 53 && wbuf == expected);

    let mut wbuf2 = [0xffff; 50];
    let ret = unsafe {
        wide_swprintf(
            wbuf2.as_mut_ptr(),
            wbuf2.len(),
            wide(b"%Z\n%hZ\n%wZ\n%hZ\n%hZ\n%wZ\n%wZ\n\0").as_ptr(),
            &raw const as1,
            &raw const as1,
            &raw const ws0,
            &raw const anull,
            null::<()>(),
            &raw const wnull,
            null::<()>(),
        )
    };
    let mut expected = wide(b"TEST\nTEST\nTEST\0XYZA\n(null)\n(null)\n(null)\n(null)\n\0\0");
    expected[49] = 0xffff;
    check(ret == 48 && wbuf2 == expected);

    if cfg!(any(ansi, all(ucrt, native_runtime))) {
        let mut wbuf3 = [0xffff; 23];
        let ret = unsafe {
            wide_swprintf(wbuf3.as_mut_ptr(), wbuf3.len(), wide(b"prefix%hZsuffix\0").as_ptr(), &raw const as0)
        };
        let mut expected = [0xffff; 23];
        expected[..11].copy_from_slice(&wide(b"prefixTEST\0"));
        check(ret == -1 && wbuf3 == expected);

        let mut wbuf4 = [0xffff; 4];
        let ret = unsafe { wide_swprintf(wbuf4.as_mut_ptr(), wbuf4.len(), wide(b"%hZ\0").as_ptr(), &raw const as0) };
        check(ret == -1 && wbuf4 == wide(b"TES\0"));
    }
}

#[cfg(printf)]
fn testcase() {
    let mut bytes = [0u8; 32];
    let result =
        unsafe { narrow(bytes.as_mut_ptr(), bytes.len(), c"%I32d\n%I32d\n%I64d\n".as_ptr(), 1i32, 1i32, 1i64) };
    check(result == 6 && bytes[..7] == *b"1\n1\n1\n\0");
}

#[cfg(printf_g_width)]
fn testcase() {
    let mut buf = [0; 64];
    let ret = unsafe { narrow(buf.as_mut_ptr(), buf.len(), c"(%10g)".as_ptr(), 100000.0f64) };
    check(ret == 12 && buf[..13] == *b"(    100000)\0");
}

#[cfg(ansi_io)]
fn testcase() {
    let mut z = [0; 80];
    let mut capital_i = [0; 80];
    let ptr = z.as_ptr();
    let usize_value = ptr as usize;
    let z_ret = unsafe { narrow(z.as_mut_ptr(), z.len(), c"%zd %p %zu\n".as_ptr(), 1isize, ptr, usize_value) };
    let i_ret =
        unsafe { narrow(capital_i.as_mut_ptr(), capital_i.len(), c"%Id %p %Iu\n".as_ptr(), 1isize, ptr, usize_value) };
    check(z_ret > 4 && z_ret == i_ret && z == capital_i && z[0] == b'1' && z[1] == b' ');
}

#[cfg(scan)]
fn testcase() {
    let mut output = [0u8; 51];
    let mut args = [core::ptr::null_mut(); 51];
    let out = output.as_mut_ptr();
    for (i, slot) in args.iter_mut().enumerate() {
        *slot = unsafe { out.add(i) };
    }
    // A Win64 va_list is a pointer to the argument slots. Each slot holds
    // exactly one destination pointer.
    let ret = unsafe {
        vsscanf(
            c"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXY".as_ptr(),
            c"%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c"
                .as_ptr(),
            args.as_ptr(),
        )
    };
    check(ret == 51 && output == *b"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXY");
}

#[unsafe(no_mangle)]
extern "C" fn main() -> i32 {
    testcase();
    0
}
