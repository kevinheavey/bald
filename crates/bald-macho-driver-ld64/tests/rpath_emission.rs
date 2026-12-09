#![cfg(kani)]

use bald_args_diagnostics::Diagnostics;
use bald_args_macho::MachoArgs;
use std::mem::ManuallyDrop;

// The CLI's native filename representation is NUL followed by lowercase hex.
// Two unequal invalid UTF-8 suffixes must survive independently.
fn cli_name(prefix_hex: &str, last: u8) -> String {
    let mut name = String::with_capacity(prefix_hex.len() + 3);
    name.push('\0');
    name.push_str(prefix_hex);
    const HEX: &[u8; 16] = b"0123456789abcdef";
    name.push(HEX[usize::from(last >> 4)] as char);
    name.push(HEX[usize::from(last & 15)] as char);
    name
}

pub fn unexpected_warning(_: &Diagnostics, _: std::fmt::Arguments<'_>) {
    panic!("duplicate warnings were disabled")
}

pub fn unexpected_format(_: std::fmt::Arguments<'_>) -> String {
    panic!("unexpected command-size diagnostic")
}

#[kani::proof]
#[kani::stub(Diagnostics::warn, unexpected_warning)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::unwind(28)]
fn rpath_deduplication_sizing_and_emission_preserve_distinct_native_bytes() {
    if kani::any() {
        check::<true>();
    } else {
        check::<false>();
    }
}

fn check<const PREFIXED: bool>() {
    let prefix: &[u8] = if PREFIXED { b"dir/a/" } else { b"" };
    let first: u8 = 0x80 | (kani::any::<u8>() & 0x3f);
    let second = first ^ 1;
    let mut options = ManuallyDrop::new(MachoArgs::default());
    options.warn_duplicate_rpath = false;
    let prefix_hex = if PREFIXED { "6469722f612f" } else { "" };
    let names = [cli_name(prefix_hex, first), cli_name(prefix_hex, second), cli_name(prefix_hex, first)];
    let paths = bald_macho_driver_ld64::rpaths(&Diagnostics::default(), &options, &names);
    assert_eq!(paths.len(), 2);
    let width: usize = if PREFIXED { 24 } else { 16 };
    let size = bald_macho_core::rpaths_size(&paths).unwrap();
    assert_eq!(size as usize, 2 * width);
    let mut out = [0xa5u8; 56];
    let mut offset = 4;
    for (i, &suffix) in [first, second].iter().enumerate() {
        let start = offset;
        bald_macho_core::put_rpath(&mut out, &mut offset, &paths[i]);
        assert_eq!(offset, start + width);
        assert!(out[start..start + 4] == [0x1c, 0, 0, 0x80]);
        assert!(out[start + 4..start + 8] == (width as u32).to_le_bytes());
        assert!(out[start + 8..start + 12] == 12u32.to_le_bytes());
        assert!(&out[start + 12..start + 12 + prefix.len()] == prefix);
        assert_eq!(out[start + 12 + prefix.len()], suffix);
        assert!(out[start + 13 + prefix.len()..offset].iter().all(|&byte| byte == 0));
    }
    assert!(out[..4].iter().chain(&out[offset..]).all(|&byte| byte == 0xa5));
    kani::cover!(true);
}
