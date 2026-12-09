#![cfg(kani)]

use bald_driver_options::{Driver, Matched, scan::operand_count};

#[kani::proof]
#[kani::unwind(12)]
fn pe_library_preserves_the_full_joined_suffix() {
    let mut bytes: [u8; 10] = kani::any();
    bytes[..2].copy_from_slice(b"-l");
    let head = bytes.utf8_chunks().next().unwrap().valid();
    let matched = Matched { short_joined: kani::any() };
    for (driver, library) in [(Driver::GnuPe, true), (Driver::Mingw, matched.short_joined), (Driver::Coff, false)] {
        let name = matched.pe_library(driver, head);
        assert_eq!(name.is_some(), head.len() > 2 && library);
        if let Some(name) = name {
            assert!(std::ptr::eq(name, &head[2..]));
        }
    }
    kani::cover!(head.len() == 2);
    kani::cover!(head.len() == bytes.len() && head.as_bytes()[2] == b'=' && !matched.short_joined);
}

#[kani::proof]
#[kani::unwind(8)]
fn pe_library_form_determines_ownership_of_the_next_word() {
    let next = if kani::any() { Some("-m") } else { Some("--") };
    let bare: bool = kani::any();
    let count = if bare {
        operand_count(Driver::GnuPe, "-l", next)
    } else {
        operand_count(Driver::GnuPe, "-lfoo", next)
    };
    assert_eq!(count, usize::from(bare));
    kani::cover!(bare && next == Some("--"));
    kani::cover!(!bare && next == Some("-m"));
}
