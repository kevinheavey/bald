#![cfg(kani)]

use bald_pe_write_headers::write_dependent_load_flags;

#[kani::proof]
#[kani::unwind(6)]
fn dependent_load_request_preserves_object_flags_and_neighboring_bytes() {
    use bald_pe_warning::{LoadConfig, Warning};

    // A config can start at an unaligned offset and can be physically shorter than its size word claims.
    let pe32: bool = kani::any();
    let at = 3;
    let end = if pe32 { 0x38 } else { 0x50 };
    let field = at + end - 2;
    let requested: u16 = kani::any();
    let present: bool = kani::any();
    let mut storage: [u8; 84] = kani::any();
    let len = usize::from(kani::any::<u8>());
    kani::assume(len <= storage.len());
    let probe = usize::from(kani::any::<u8>());
    kani::assume(probe < storage.len());
    let size = u32::from_le_bytes(storage[at..at + 4].try_into().unwrap());
    let before = storage[probe];
    let usable = present && len >= at + end && size >= end as u32;
    let actual = std::num::NonZeroU16::new(requested)
        .and_then(|flags| write_dependent_load_flags(&mut storage[..len], present.then_some(at), flags, pe32));
    let warning = if requested == 0 {
        None
    } else if !present {
        Some(LoadConfig::MissingLoadConfig)
    } else if !usable {
        Some(LoadConfig::NoDependentLoadFlags)
    } else {
        None
    };
    let reported = match actual {
        None => None,
        Some(Warning::LoadConfig(reason)) => Some(reason),
        Some(_) => panic!("unexpected warning from dependent load flags"),
    };
    assert_eq!(reported, warning);
    let expected = if usable && requested != 0 && (field..field + 2).contains(&probe) {
        requested.to_le_bytes()[probe - field]
    } else {
        before
    };
    assert_eq!(storage[probe], expected);
    kani::cover!(usable && requested == 0 && probe == field && before != 0);
    kani::cover!(usable && requested != 0 && probe == field + 1);
    kani::cover!(present && len == at + end - 1 && size >= end as u32);
}
