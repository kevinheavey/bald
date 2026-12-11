#![cfg(kani)]

use bald_macho_fat::fat_slice_for;

const X86: i32 = 0x0100_0007;
const ARM: i32 = 0x0100_000c;

// Arrange a different CPU before either candidate. Keeping immutable file
// offsets concrete lets Kani concentrate on the requested subtype.
const fn fixture(wide: bool, cpu: i32, members: [u8; 2]) -> [u8; 107] {
    let mut image = [0u8; 107];
    image[0] = 0xca;
    image[1] = 0xfe;
    image[2] = 0xba;
    image[3] = if wide { 0xbf } else { 0xbe };
    image[7] = 3;
    let mut i = 0;
    while i < 3 {
        let at = 8 + i * if wide { 32 } else { 20 };
        let kind = if i > 0 {
            cpu
        } else if cpu == ARM {
            X86
        } else {
            ARM
        };
        let bytes = kind.to_be_bytes();
        let mut j = 0;
        while j < 4 {
            image[at + j] = bytes[j];
            j += 1;
        }
        image[at + 4] = 0x80;
        image[at + 7] = if i == 0 { 0 } else { members[i - 1] };
        image[at + if wide { 15 } else { 11 }] = 104 + i as u8;
        image[at + if wide { 23 } else { 15 }] = 1;
        image[104 + i] = 0xa0 + i as u8;
        i += 1;
    }
    image
}

static INTEL: [u8; 107] = fixture(false, X86, [8, 3]);
static APPLE: [u8; 107] = fixture(true, ARM, [0, 2]);

#[allow(dead_code, reason = "called through kani::stub")]
fn unexpected_format(_: std::fmt::Arguments<'_>) -> String {
    panic!("formatted a diagnostic despite a matching CPU")
}

#[kani::proof]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(5)]
fn fat32_prefers_the_requested_intel_subtype() {
    let request: Option<i32> = kani::any();
    let result = std::mem::ManuallyDrop::new(fat_slice_for("intel", &INTEL, X86, request));
    let subtype = request.unwrap_or(3) & 0x00ff_ffff;
    // The first matching CPU (Haswell) is the fallback for unknown subtypes.
    let expected = if subtype == 3 { 0xa2 } else { 0xa1 };
    assert!(matches!(result.as_ref(), Ok(bytes) if **bytes == [expected]));
    kani::cover!(request.is_none());
    kani::cover!(request.is_some() && subtype == 3);
    kani::cover!(subtype != 3 && subtype != 8);
}

#[kani::proof]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(5)]
fn fat64_prefers_the_requested_apple_subtype() {
    let request: Option<i32> = kani::any();
    let result = std::mem::ManuallyDrop::new(fat_slice_for("apple", &APPLE, ARM, request));
    let subtype = request.unwrap_or(0) & 0x00ff_ffff;
    let expected = if subtype == 2 { 0xa2 } else { 0xa1 };
    assert!(matches!(result.as_ref(), Ok(bytes) if **bytes == [expected]));
    kani::cover!(request.is_none());
    kani::cover!(subtype == 2);
    kani::cover!(subtype != 0 && subtype != 2);
}
