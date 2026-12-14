use super::{FileOffset, Lma, Magic, OutputSection, Pages, Pow2Alignment, Step};
use bald_elf_types::{SHF_ALLOC, SHF_WRITE, SHT_PROGBITS};

fn section(size: u64) -> OutputSection {
    OutputSection {
        mbind_node: 0,
        name: Box::default(),
        flags: SHF_ALLOC | SHF_WRITE,
        sh_type: SHT_PROGBITS,
        script_command: None,
        align: 8,
        size,
        entsize: 0,
        addr: 0,
        lma: Lma::new(0),
        offset: FileOffset::new(0),
        rank: 0,
        inputs: bald_output_section_bits::HostedInputs::ORDINARY,
        script_name_primary: false,
        backend_metadata: bald_output_section_bits::BackendMetadata::NONE,
        script_input_policy: bald_output_section_bits::ScriptInputPolicy::NONE,
    }
}

// Given an eligible lazy GOT with whole words, solve for the least gap
// that makes address + gap + prefix divisible by the protection page.
// Use the additive inverse of the low bits, independently of align_up.
#[kani::proof]
#[kani::unwind(48)]
fn lazy_got_places_the_first_writable_slot_on_the_protection_boundary() {
    let bits = kani::any_where(|n: &u8| *n >= 3 && *n < 64);
    let load_bits = kani::any_where(|n: &u8| *n >= bits && *n < 64);
    let page = 1u64 << bits;
    let load = 1u64 << load_bits;
    let pages = Pages { load: Pow2Alignment::new(load).unwrap(), relro: Pow2Alignment::new(page).unwrap() };
    let word = if kani::any() { 4 } else { 8 };
    let prefix = kani::any_where(|n: &u64| *n > 0 && *n & (word - 1) == 0);
    let size = kani::any_where(|n: &u64| *n >= prefix);
    let addr: u64 = kani::any();
    let file: u64 = kani::any();
    let gap = addr.wrapping_neg().wrapping_sub(prefix) & (page - 1);
    let start = u128::from(addr) + u128::from(gap);
    let offset = u128::from(file) + u128::from(gap);
    let limit = u128::from(u64::MAX);
    let (mut va, mut off) = (addr, file);
    let result = pages.lazy_got(&mut va, &mut off, prefix);
    if start + u128::from(prefix) > limit || offset > limit {
        let address_error = start + u128::from(prefix) > limit;
        assert!(matches!(
            (result, address_error),
            (Err("lazy GOT header address overflows"), true) | (Err("lazy GOT header file offset overflows"), false)
        ));
        assert!(va == addr && off == file);
        kani::cover!(address_error && addr.checked_add(prefix).is_some(), "rounding crosses the address limit");
        kani::cover!(!address_error, "file padding overflow");
        return;
    }
    assert!(result.is_ok());
    assert!(u128::from(va) == start);
    assert_eq!(u128::from(off), offset);
    assert_eq!((va + prefix) & (page - 1), 0);
    assert!(va - addr < page);
    assert_eq!(va.wrapping_sub(off) & (load - 1), addr.wrapping_sub(file) & (load - 1));
    let mut got = section(size);
    got.align = word;
    let placed = super::place_label(
        Step {
            section: &mut got,
            magic: Magic::Normal,
            page: pages.relro,
            relro: false,
            segment_address: addr,
            segment_offset: file,
            address: &mut va,
            offset: &mut off,
            relro_start: &mut None,
            relro_end: &mut 0,
            previous_relro: &mut false,
            wrote_writable: &mut true,
            tbss_cursor: &mut None,
        },
        false,
    );
    let fits = start.max(offset) + u128::from(size) <= limit;
    assert_eq!(placed.is_some(), fits);
    if fits {
        assert_eq!(u128::from(got.addr), start);
        assert_eq!(u128::from(got.offset.get()), offset);
        assert_eq!(u128::from(va), start + u128::from(size));
        assert_eq!(u128::from(off), offset + u128::from(size));
    }
    kani::cover!(fits && gap == 0 && word == 4, "already aligned 32-bit header");
    kani::cover!(
        fits && size > prefix
            && prefix == 24
            && page == 65536
            && load == 2097152
            && (got.addr + prefix) & (load - 1) != 0,
        "first lazy slot inside a large LOAD page"
    );
    kani::cover!(fits && load == page && gap == page - 1, "maximal gap on equal pages");
    kani::cover!(!fits && size > prefix, "header fits and later slots overflow");
}
