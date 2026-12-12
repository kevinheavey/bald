#![cfg(kani)]

use bald_pe_write_headers::{HeaderInputs, header_options, write_headers};
use bald_pe_write_plan::PeOptions;
use std::mem::ManuallyDrop;

// Valid headers on this path require no formatted error. If formatting is
// reached, fail the proof immediately rather than exploring the formatter.
pub fn unexpected_format(_: std::fmt::Arguments<'_>) -> String {
    panic!("formatted a diagnostic while encoding valid headers")
}

pub fn unexpected_error<T>(_: bald_error_core::ErrorKind, error: T) -> bald_error_core::Error {
    std::mem::forget(error);
    panic!("writer rejected valid header inputs")
}

#[kani::proof]
#[kani::stub(bald_error::categorize, unexpected_error)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(6)]
fn pe_protection_options_survive_header_encoding() {
    // Keep byte offsets concrete for each of the four physical header layouts.
    match (kani::any(), kani::any()) {
        (false, false) => check_header(false, false),
        (false, true) => check_header(false, true),
        (true, false) => check_header(true, false),
        (true, true) => check_header(true, true),
    }
}

fn check_header(pe32: bool, gnu: bool) {
    let fixed = kani::any();
    let dll = kani::any();
    let nx = kani::any();
    let entropy = kani::any();
    let dynamic = kani::any();
    let guard = kani::any();
    let no_seh = kani::any();
    let extra = kani::any::<u16>() & !0x4560;
    let mut opts = ManuallyDrop::new(PeOptions::default());
    opts.image.machine = if pe32 { 0x14c } else { 0x8664 };
    opts.gnu_ld = gnu;
    let base = if pe32 { u64::from(kani::any::<u32>()) } else { kani::any() };
    let large = kani::any();
    let file_flags: u16 = kani::any();
    opts.image.base = base;
    opts.image.large_address_aware = large;
    opts.image.file_characteristics = file_flags;
    opts.image.fixed = fixed;
    opts.image.dll = dll;
    opts.image.nx_compat = nx;
    opts.image.high_entropy_va = entropy;
    opts.image.dynamic_base = dynamic;
    opts.guard_cf = guard;
    opts.image.dll_characteristics = extra;
    let rva: u32 = kani::any();
    let size: u32 = kani::any();
    let inputs = HeaderInputs { reloc_rva: rva.into(), reloc_size: size.into(), ..empty_inputs(&opts, no_seh) };
    let mut image = [0u8; 512];
    assert!(ManuallyDrop::new(write_headers(&mut image, &inputs)).is_ok());
    let word = |offset: usize| u16::from_le_bytes(image[offset..offset + 2].try_into().unwrap());
    let dword = |offset: usize| u32::from_le_bytes(image[offset..offset + 4].try_into().unwrap());
    let pe = dword(0x3c) as usize;
    assert_eq!(&image[pe..pe + 4], b"PE\0\0");
    let characteristics = word(pe + 22);
    let expected =
        file_flags | 2 | u16::from(fixed) | (u16::from(large) << 5) | (u16::from(pe32) << 8) | (u16::from(dll) << 13);
    assert_eq!(characteristics, expected);
    let optional = pe + 24;
    assert_eq!(word(optional), if pe32 { 0x10b } else { 0x20b });
    let encoded_base = if pe32 {
        u64::from(dword(optional + 28))
    } else {
        u64::from_le_bytes(image[optional + 24..optional + 32].try_into().unwrap())
    };
    assert_eq!(encoded_base, base);
    let flags = word(optional + 70);
    for (bit, expected) in [(0x20, entropy), (0x40, dynamic), (0x100, nx), (0x400, no_seh), (0x4000, guard)] {
        assert_eq!(flags & bit != 0, expected);
    }
    assert_eq!(flags & !0x4560, extra);
    let directory = optional + if pe32 { 96 } else { 112 } + 5 * 8;
    assert_eq!(dword(directory), if size == 0 { 0 } else { rva });
    assert_eq!(dword(directory + 4), size);
    kani::cover!(pe32 && size > 0 && !fixed && dynamic);
    kani::cover!(!pe32 && size == 0 && fixed && !dynamic);
}

fn empty_inputs(opts: &PeOptions, no_seh: bool) -> HeaderInputs<'_> {
    HeaderInputs {
        options: header_options(opts, no_seh),
        dos_stub: None,
        output_sections: &[],
        section_order: &[],
        statement_only: &[],
        text_section: None,
        entry_rva: 0,
        image_end: 0x1000,
        headers_size: 512,
        reloc_rva: 0,
        reloc_size: 0,
        import_dirs: [0; 4],
        exception_dir: [0; 2],
        export_dir: [0; 2],
        tls_dir: [0; 2],
        debug_dir: [0; 2],
        delay_dir: [0; 2],
        load_config_dir: [0; 2],
        resource_dir: [0; 2],
    }
}

#[kani::proof]
#[kani::stub(bald_error::categorize, unexpected_error)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(8)]
fn pe_version_fields_and_subsystem_reach_their_distinct_header_offsets() {
    match (kani::any(), kani::any()) {
        (false, false) => check_versions(false, false),
        (false, true) => check_versions(false, true),
        (true, false) => check_versions(true, false),
        (true, true) => check_versions(true, true),
    }
}

fn check_versions(pe32: bool, gnu: bool) {
    let fields: [u16; 7] = kani::any();
    let mut opts = ManuallyDrop::new(PeOptions::default());
    opts.image.machine = if pe32 { 0x14c } else { 0x8664 };
    opts.gnu_ld = gnu;
    opts.image.base = 0x400000;
    opts.image.os_version = (fields[0], fields[1]);
    opts.image.version = (fields[2], fields[3]);
    opts.image.subsystem_version = (fields[4], fields[5]);
    opts.image.subsystem = fields[6];
    let mut image = [0; 512];
    let inputs = empty_inputs(&opts, false);
    assert!(ManuallyDrop::new(write_headers(&mut image, &inputs)).is_ok());
    let pe = u32::from_le_bytes(image[0x3c..0x40].try_into().unwrap()) as usize;
    assert_eq!(&image[pe..pe + 4], b"PE\0\0");
    let optional = pe + 24;
    let word = |offset: usize| u16::from_le_bytes(image[optional + offset..optional + offset + 2].try_into().unwrap());
    assert_eq!(word(0), if pe32 { 0x10b } else { 0x20b });
    assert_eq!(word(40), fields[0]);
    assert_eq!(word(42), fields[1]);
    assert_eq!(word(44), fields[2]);
    assert_eq!(word(46), fields[3]);
    assert_eq!(word(48), fields[4]);
    assert_eq!(word(50), fields[5]);
    assert_eq!(word(68), fields[6]);
    kani::cover!(matches!(fields, [12, 0, 0, 0, 8, 9, 3]));
}

#[kani::proof]
#[kani::stub(bald_error::categorize, unexpected_error)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(6)]
fn stack_and_heap_sizes_reach_the_four_width_specific_header_fields() {
    match (kani::any(), kani::any()) {
        (false, false) => check_sizes(false, false),
        (false, true) => check_sizes(false, true),
        (true, false) => check_sizes(true, false),
        (true, true) => check_sizes(true, true),
    }
}

fn check_sizes(pe32: bool, gnu: bool) {
    let fields: [u64; 4] = if pe32 { kani::any::<[u32; 4]>().map(u64::from) } else { kani::any() };
    let mut opts = ManuallyDrop::new(PeOptions::default());
    opts.image.machine = if pe32 { 0x14c } else { 0x8664 };
    opts.gnu_ld = gnu;
    opts.image.base = 0x400000;
    [opts.image.stack_reserve, opts.image.stack_commit, opts.image.heap_reserve, opts.image.heap_commit] = fields;
    let mut image = [0; 512];
    assert!(ManuallyDrop::new(write_headers(&mut image, &empty_inputs(&opts, false))).is_ok());
    let pe = u32::from_le_bytes(image[0x3c..0x40].try_into().unwrap()) as usize;
    let optional = pe + 24;
    assert_eq!(u16::from_le_bytes(image[optional..optional + 2].try_into().unwrap()), if pe32 { 0x10b } else { 0x20b });
    for (i, expected) in fields.into_iter().enumerate() {
        let actual = if pe32 {
            let start = optional + 72 + i * 4;
            u64::from(u32::from_le_bytes(image[start..start + 4].try_into().unwrap()))
        } else {
            let start = optional + 72 + i * 8;
            u64::from_le_bytes(image[start..start + 8].try_into().unwrap())
        };
        assert_eq!(actual, expected);
    }
    kani::cover!(pe32 && fields[0] == 0 && fields[1] > fields[0]);
    kani::cover!(!pe32 && fields[3] > u64::from(u32::MAX));
}
