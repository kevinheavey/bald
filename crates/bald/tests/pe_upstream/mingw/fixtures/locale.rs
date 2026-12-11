//! MinGW-w64 locale, classification, and multibyte conversion programs.
#![no_std]
#![allow(dead_code, unused_imports)]

mod runtime;

use core::ffi::{CStr, c_char};
use core::ptr::{null, null_mut};
use core::sync::atomic::{AtomicI32, Ordering::Relaxed};
use runtime::check;

type State = u32; // The conversion-state fixtures run with the legacy CRT.
type Handler = extern "C" fn(*const u16, *const u16, *const u16, u32, usize);

const WEOF: u16 = u16::MAX;
const EINVAL: i32 = 22;
const EILSEQ: i32 = 42;
const INVALID: usize = usize::MAX;
const INCOMPLETE: usize = usize::MAX - 1;

unsafe extern "C" {
    fn setlocale(category: i32, locale: *const c_char) -> *const c_char;
    fn ___mb_cur_max_func() -> i32;
    fn _errno() -> *mut i32;
    fn btowc(c: i32) -> u16;
    fn wctob(c: u16) -> i32;
    fn wctype(name: *const c_char) -> u16;
    fn iswctype(c: u16, kind: u16) -> i32;
    fn wctrans(name: *const c_char) -> u16;
    fn towctrans(c: u16, transform: u16) -> u16;
    fn towlower(c: u16) -> u16;
    fn towupper(c: u16) -> u16;
    fn mbrlen(src: *const u8, size: usize, state: *mut State) -> usize;
    fn mbrtowc(dst: *mut u16, src: *const u8, size: usize, state: *mut State) -> usize;
    fn wcrtomb(dst: *mut u8, src: u16, state: *mut State) -> usize;
    fn mbsrtowcs(dst: *mut u16, src: *mut *const u8, size: usize, state: *mut State) -> usize;
    fn wcsrtombs(dst: *mut u8, src: *mut *const u16, size: usize, state: *mut State) -> usize;
    fn mbsinit(state: *const State) -> i32;
    fn wcstok(input: *mut u16, separators: *const u16, state: *mut *mut u16) -> *mut u16;
    fn wcstok_s(input: *mut u16, separators: *const u16, state: *mut *mut u16) -> *mut u16;
    fn wcscmp(a: *const u16, b: *const u16) -> i32;
    fn _set_invalid_parameter_handler(handler: Option<Handler>) -> Option<Handler>;
}

macro_rules! classes {
    ($($id:ident, $wid:ident, $name:literal),+ $(,)?) => {
        unsafe extern "C" {
            $(
                fn $id(c: i32) -> i32;
                fn $wid(c: u16) -> i32;
            )+
        }
        const NARROW: &[unsafe extern "C" fn(i32) -> i32] = &[$($id),+];
        const WIDE: &[unsafe extern "C" fn(u16) -> i32] = &[$($wid),+];
        const NAMES: &[&CStr] = &[$($name),+];
    };
}
classes!(
    isalnum, iswalnum, c"alnum", isalpha, iswalpha, c"alpha", isblank, iswblank, c"blank", iscntrl, iswcntrl, c"cntrl",
    isdigit, iswdigit, c"digit", isgraph, iswgraph, c"graph", islower, iswlower, c"lower", isprint, iswprint, c"print",
    ispunct, iswpunct, c"punct", isspace, iswspace, c"space", isupper, iswupper, c"upper", isxdigit, iswxdigit,
    c"xdigit",
);

fn locale(name: &CStr) -> bool {
    let enabled = !unsafe { setlocale(0, name.as_ptr()) }.is_null(); // LC_ALL
    unsafe { *_errno() = 0 };
    enabled
}

fn mb_max() -> usize {
    unsafe { ___mb_cur_max_func() as usize }
}

fn expected(c: u8) -> [bool; 12] {
    [
        c.is_ascii_alphanumeric(),
        c.is_ascii_alphabetic(),
        matches!(c, b' ' | b'\t'),
        c.is_ascii_control(),
        c.is_ascii_digit(),
        c.is_ascii_graphic(),
        c.is_ascii_lowercase(),
        c == b' ' || c.is_ascii_graphic(),
        c.is_ascii_punctuation(),
        c == b' ' || (9..=13).contains(&c),
        c.is_ascii_uppercase(),
        c.is_ascii_hexdigit(),
    ]
}

#[cfg(ctype)]
fn test() -> i32 {
    check(locale(c"C"));
    for c in 0..=127u8 {
        for (want, (&narrow, &wide)) in expected(c).into_iter().zip(NARROW.iter().zip(WIDE)) {
            let actual = unsafe { if cfg!(wide) { wide(u16::from(c)) } else { narrow(i32::from(c)) } };
            check((actual != 0) == want);
        }
    }
    0
}

#[cfg(iswctype)]
fn test() -> i32 {
    if !locale(c"English_United States") {
        return 77;
    }
    for (&name, &classify) in NAMES.iter().zip(WIDE) {
        let class = unsafe { wctype(name.as_ptr()) };
        if !cfg!(native_runtime) && cfg!(ucrt) && name == c"blank" {
            continue; // Wine's UCRT does not expose this descriptor.
        }
        check(class != 0);
        for c in 0..=WEOF {
            check(unsafe { classify(c) == iswctype(c, class) });
        }
    }
    0
}

#[cfg(towctrans)]
fn test() -> i32 {
    if !locale(c"English_United States") {
        return 77;
    }
    let lower = unsafe { wctrans(c"tolower".as_ptr()) };
    let upper = unsafe { wctrans(c"toupper".as_ptr()) };
    check(lower != 0 && upper != 0);
    for c in 0..=WEOF {
        unsafe {
            check(towctrans(c, 0) == c && towctrans(c, lower) == towlower(c) && towctrans(c, upper) == towupper(c));
        }
    }
    0
}

#[cfg(any(btowc, wctob))]
fn test() -> i32 {
    check(locale(c"C"));
    let full_c_locale = !cfg!(ucrt) || cfg!(native_runtime) || !cfg!(btowc);
    for c in 0..if full_c_locale { 256 } else { 128 } {
        if cfg!(btowc) {
            check(unsafe { btowc(c) } == c as u16);
        } else {
            check(unsafe { wctob(c as u16) } == c);
        }
    }
    if cfg!(btowc) && full_c_locale {
        for c in -128i32..0 {
            check(unsafe { btowc(c) } == if c == -1 { WEOF } else { c as u8 as u16 });
        }
    } else if cfg!(wctob) {
        for c in 256..=WEOF {
            check(unsafe { wctob(c) } == -1);
        }
    }

    for (name, width) in [(c".1252", 1), (c".932", 2), (c".UTF-8", 4)] {
        if width == 4 && !cfg!(ucrt) || !locale(name) {
            continue;
        }
        check(mb_max() == width);
        for c in 0..128 {
            check(unsafe { if cfg!(btowc) { btowc(c) == c as u16 } else { wctob(c as u16) == c } });
        }
        match (cfg!(btowc), width) {
            (true, 1) => {
                for c in 128..256 {
                    check(unsafe { btowc(c) } != WEOF);
                }
            }
            (true, 2) => {
                for c in (0x81..=0x9f).chain(0xe0..=0xfc) {
                    check(unsafe { btowc(c) } == WEOF);
                }
            }
            (true, 4) if cfg!(native_runtime) => {
                for c in 128..256 {
                    check(unsafe { btowc(c) } == WEOF);
                }
            }
            (false, 1) => {
                for c in 0x80..=0xffu16 {
                    let byte = unsafe { wctob(c) };
                    match c {
                        0x80 | 0x8e | 0x9e => {}
                        0x81 | 0x8d | 0x8f | 0x90 | 0x9d | 0xa0..=0xff => check(byte == i32::from(c)),
                        _ => check(byte == -1 || byte as u8 != c as u8),
                    }
                }
            }
            (false, 2) => {
                for c in ['日', '本', '語', '。'] {
                    check(unsafe { wctob(c as u16) } == -1);
                }
            }
            (false, 4) => {
                for c in 128..=WEOF {
                    check(unsafe { wctob(c) } == -1);
                }
            }
            _ => {}
        }
    }
    0
}

fn clean(state: &State, errno: i32) {
    unsafe { check(mbsinit(state) != 0 && *_errno() == errno) };
}

#[cfg(any(mbrlen, mbrtowc))]
fn test() -> i32 {
    if cfg!(ucrt) {
        return 77;
    }
    let mut state = 0;
    let mut out = WEOF;
    let mut call = |input, len, state: &mut State| unsafe {
        if cfg!(mbrlen) { mbrlen(input, len, state) } else { mbrtowc(&mut out, input, len, state) }
    };
    // The output is observed through a separate conversion so that lengths,
    // output storage, and conversion state can all be checked.
    check(locale(c"C") && mb_max() == 1);
    for c in 0..=255u8 {
        check(call(&c, 1, &mut state) == usize::from(c != 0));
        clean(&state, 0);
        if cfg!(mbrtowc) {
            let mut decoded = WEOF;
            unsafe { mbrtowc(&mut decoded, &c, 1, &mut state) };
            check(decoded == u16::from(c));
        }
    }
    state = u32::from(b'a');
    check(call(b"a".as_ptr(), 1, &mut state) == INVALID);
    check(unsafe { mbsinit(&state) == 0 && *_errno() == EINVAL });
    state = 0;
    if locale(c".1252") {
        check(mb_max() == 1);
        for c in 0..=255u8 {
            check(call(&c, 1, &mut state) == usize::from(c != 0));
            clean(&state, 0);
        }
    }
    if locale(c".932") {
        check(mb_max() == 2);
        for c in 0..128u8 {
            check(call(&c, 1, &mut state) == usize::from(c != 0));
            clean(&state, 0);
        }
        let bytes = [0x81, 0x81];
        check(call(bytes.as_ptr(), 1, &mut state) == INCOMPLETE);
        check(unsafe { mbsinit(&state) == 0 && *_errno() == 0 });
        check(call((&bytes[1]) as *const u8, 1, &mut state) == 1);
        clean(&state, 0);
        check(call(bytes.as_ptr(), 2, &mut state) == 2);
        clean(&state, 0);
        check(call([0x81, 0].as_ptr(), 2, &mut state) == INVALID);
        clean(&state, EILSEQ);
    }
    0
}

#[cfg(wcrtomb)]
fn test() -> i32 {
    if cfg!(ucrt) {
        return 77;
    }
    check(locale(c"C") && mb_max() == 1);
    let mut state = 0;
    for c in 0..256u16 {
        let mut out = 0xff;
        check(unsafe { wcrtomb(&mut out, c, &mut state) } == 1 && out == c as u8);
        clean(&state, 0);
    }
    state = 1;
    let mut out = [0xff; 2];
    check(unsafe { wcrtomb(out.as_mut_ptr(), 0, &mut state) } == INVALID);
    check(out == [0xff; 2] && unsafe { *_errno() == EINVAL && mbsinit(&state) == 0 });
    unsafe { *_errno() = 0 };
    check(unsafe { wcrtomb(null_mut(), WEOF, &mut state) } == 1);
    clean(&state, 0);
    check(unsafe { wcrtomb(out.as_mut_ptr(), '語' as u16, &mut state) } == INVALID);
    check(out == [0xff; 2]);
    clean(&state, EILSEQ);

    for (name, limit) in [(c".1252", 1), (c".932", 2)] {
        if !locale(name) {
            continue;
        }
        check(mb_max() == limit);
        for c in 0..128u16 {
            check(unsafe { wcrtomb(out.as_mut_ptr(), c, &mut state) } == 1 && out[0] == c as u8);
            clean(&state, 0);
        }
        if limit == 2 {
            for c in ['日', '本', '語', '。'] {
                check(unsafe { wcrtomb(out.as_mut_ptr(), c as u16, &mut state) } == 2);
                check(out[0] != 0 && out[1] != 0);
            }
        }
        for c in 0xd800..=0xdfff {
            out = [0xff; 2];
            check(unsafe { wcrtomb(out.as_mut_ptr(), c, &mut state) } == INVALID);
            check(out == [0xff; 2]);
            clean(&state, EILSEQ);
            unsafe { *_errno() = 0 };
        }
    }
    0
}

const fn widen<const N: usize>(s: &[u8; N]) -> [u16; N] {
    let mut wide = [0; N];
    let mut i = 0;
    while i < N {
        wide[i] = s[i] as u16;
        i += 1;
    }
    wide
}

#[cfg(any(mbsrtowcs, wcsrtombs))]
fn convert(bytes: &[u8], units: &[u16], prefix_bytes: usize, prefix_units: usize) {
    let mut state = 0;
    if cfg!(mbsrtowcs) {
        let mut inptr = bytes.as_ptr();
        let mut out = [WEOF; 64];
        let len = units.len() - 1;
        check(unsafe { mbsrtowcs(null_mut(), &mut inptr, 0, &mut state) } == len && inptr == bytes.as_ptr());
        clean(&state, 0);
        check(unsafe { mbsrtowcs(out.as_mut_ptr(), &mut inptr, out.len(), &mut state) } == len && inptr.is_null());
        check(unsafe { core::slice::from_raw_parts(out.as_ptr(), units.len()) } == units);
        clean(&state, 0);
        out.fill(WEOF);
        inptr = bytes.as_ptr();
        check(unsafe { mbsrtowcs(out.as_mut_ptr(), &mut inptr, prefix_units, &mut state) } == prefix_units);
        check(
            inptr == unsafe { bytes.as_ptr().add(prefix_bytes) } && unsafe { *out.as_ptr().add(prefix_units) } == WEOF,
        );
        clean(&state, 0);
    } else {
        let mut inptr = units.as_ptr();
        let mut out = [0xff; 64];
        let len = bytes.len() - 1;
        check(unsafe { wcsrtombs(null_mut(), &mut inptr, 0, &mut state) } == len && inptr == units.as_ptr());
        clean(&state, 0);
        check(unsafe { wcsrtombs(out.as_mut_ptr(), &mut inptr, out.len(), &mut state) } == len && inptr.is_null());
        check(unsafe { core::slice::from_raw_parts(out.as_ptr(), bytes.len()) } == bytes);
        clean(&state, 0);
        out.fill(0xff);
        inptr = units.as_ptr();
        check(unsafe { wcsrtombs(out.as_mut_ptr(), &mut inptr, prefix_bytes, &mut state) } == prefix_bytes);
        check(
            inptr == unsafe { units.as_ptr().add(prefix_units) } && unsafe { *out.as_ptr().add(prefix_bytes) } == 0xff,
        );
        clean(&state, 0);
    }
}

#[cfg(any(mbsrtowcs, wcsrtombs))]
fn test() -> i32 {
    if cfg!(ucrt) {
        return 77;
    }
    let ascii = b"Simple English string.\0";
    let latin = b"aA\xc0\xe0eE\xc8\xe8\xcb\xeb\0";
    check(locale(c"C"));
    convert(ascii, &widen(ascii), 10, 10);
    convert(latin, &widen(latin), 5, 5);
    if locale(c".1252") {
        convert(ascii, &widen(ascii), 10, 10);
        convert(latin, &widen(latin), 5, 5);
    }
    if locale(c".932") {
        convert(ascii, &widen(ascii), 10, 10);
        convert(
            b"\x93\xfa\x96\x7b\x8c\xea\x83\x65\x83\x4e\x83\x58\x83\x67\0",
            &[0x65e5, 0x672c, 0x8a9e, 0x30c6, 0x30af, 0x30b9, 0x30c8, 0],
            6,
            3,
        );
        convert(
            b"\x93\xfani\x96\x7bhon\x8c\xeago\0",
            &[0x65e5, 110, 105, 0x672c, 104, 111, 110, 0x8a9e, 103, 111, 0],
            6,
            4,
        );

        let mut state = 0;
        if cfg!(mbsrtowcs) {
            let bad = b"\x93\xfa\x96\x7b\x8c\0";
            let mut inptr = bad.as_ptr();
            check(unsafe { mbsrtowcs(null_mut(), &mut inptr, 0, &mut state) } == INVALID && inptr == bad.as_ptr());
            clean(&state, EILSEQ);
            unsafe { *_errno() = 0 };
            let mut out = [WEOF; 8];
            check(unsafe { mbsrtowcs(out.as_mut_ptr(), &mut inptr, out.len(), &mut state) } == INVALID);
            check(inptr == unsafe { bad.as_ptr().add(4) } && out[..3] == [0x65e5, 0x672c, WEOF]);
        } else {
            let bad = [0x30c6, 0x304f, WEOF, 0x30c8, 0];
            let mut inptr = bad.as_ptr();
            check(unsafe { wcsrtombs(null_mut(), &mut inptr, 0, &mut state) } == INVALID && inptr == bad.as_ptr());
            clean(&state, EILSEQ);
            unsafe { *_errno() = 0 };
            let mut out = [0xff; 8];
            check(unsafe { wcsrtombs(out.as_mut_ptr(), &mut inptr, out.len(), &mut state) } == INVALID);
            check(inptr == unsafe { bad.as_ptr().add(2) } && out[..5] == [0x83, 0x65, 0x82, 0xad, 0xff]);
        }
        clean(&state, EILSEQ);
    }
    0
}

static HANDLER_ERRNO: AtomicI32 = AtomicI32::new(-1);

extern "C" fn invalid_parameter(_: *const u16, _: *const u16, _: *const u16, _: u32, _: usize) {
    HANDLER_ERRNO.store(unsafe { *_errno() }, Relaxed);
}

#[cfg(wcstok_s)]
fn test() -> i32 {
    let delimiter = widen(b" \0");
    let input = widen(b"ABC CDE FGH\0");
    let tokenize: [unsafe extern "C" fn(*mut u16, *const u16, *mut *mut u16) -> *mut u16; 2] = [wcstok, wcstok_s];
    let previous = unsafe { _set_invalid_parameter_handler(Some(invalid_parameter)) };
    for call in tokenize {
        let mut text = input;
        let mut state = null_mut();
        let mut source = text.as_mut_ptr();
        unsafe { *_errno() = -1 };
        for expected in [b"ABC\0", b"CDE\0", b"FGH\0"] {
            let token = unsafe { call(source, delimiter.as_ptr(), &mut state) };
            check(!token.is_null() && unsafe { wcscmp(token, widen(expected).as_ptr()) } == 0);
            source = null_mut();
        }
        check(unsafe { call(null_mut(), delimiter.as_ptr(), &mut state) }.is_null());
        check(unsafe { *_errno() } == -1 && HANDLER_ERRNO.load(Relaxed) == -1);
    }

    let mut text = input;
    let mut state = null_mut();
    if !cfg!(ucrt) {
        check(unsafe { wcstok(null_mut(), [0u16].as_ptr(), &mut state) }.is_null());
        check(unsafe { *_errno() } == -1 && HANDLER_ERRNO.load(Relaxed) == -1);
    }

    let ctx = &raw mut state;
    for (src, sep, ctx) in [
        (null_mut(), delimiter.as_ptr(), ctx),
        (text.as_mut_ptr(), delimiter.as_ptr(), null_mut()),
        (text.as_mut_ptr(), null(), ctx),
    ] {
        unsafe { *_errno() = -1 };
        HANDLER_ERRNO.store(-1, Relaxed);
        check(unsafe { wcstok_s(src, sep, ctx) }.is_null());
        check(unsafe { *_errno() } == EINVAL && HANDLER_ERRNO.load(Relaxed) == EINVAL);
    }
    unsafe { _set_invalid_parameter_handler(previous) };
    0
}

#[unsafe(no_mangle)]
extern "C" fn main() -> i32 {
    test()
}
