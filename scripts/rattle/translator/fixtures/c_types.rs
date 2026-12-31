fn main() {
    let signed: cty::c_char = -128i8;
    let unsigned: cty::c_uchar = 255u8;
    let full: cty::c_long = i64::MIN;
    let upper: cty::c_ulong = u64::MAX;
    let number: cty::c_int = -1i32;
    let offset: cty::ptrdiff_t = -3isize;
    let size: cty::size_t = 17usize;
    assert_eq!(core::mem::size_of::<cty::c_char>(), 1);
    assert_eq!(core::mem::size_of::<cty::c_long>(), 8);
    assert_eq!(core::mem::align_of::<cty::c_long>(), 8);
    assert_eq!(core::mem::size_of::<*mut cty::c_void>(), 8);
    println!("{signed} {unsigned} {full} {upper} {number} {offset} {size}");
}
