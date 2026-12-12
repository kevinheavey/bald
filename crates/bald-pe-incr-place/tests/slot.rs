#![cfg(kani)]

use bald_pe_incr_gaps::reuse::Request;
use bald_pe_incr_model::SectionState;

#[kani::proof]
#[kani::unwind(3)]
fn reuse_requires_alignment_backing_unchanged_pins_and_suffix_order() {
    let (rva, off, capacity, raw): (u64, u64, u64, u64) = kani::any();
    let size = u64::from(kani::any::<u32>());
    let power: u8 = kani::any();
    kani::assume(size > 0 && power <= 13);
    let align = 1u64 << power;
    let bss: bool = kani::any();
    let start = u128::from(rva) + u128::from(off);
    let end = start + u128::from(capacity);
    // The old slot and the symbol RVAs must be representable. A COFF
    // symbol's value within a section is a 32-bit offset.
    kani::assume(end <= u128::from(u64::MAX));
    let pins = [(u64::from(kani::any::<u32>()), kani::any()), (u64::from(kani::any::<u32>()), kani::any())];
    let mut blocked = false;
    for (value, address) in pins {
        let relocated = start + u128::from(value);
        kani::assume(relocated <= u128::from(u64::MAX));
        let old = u128::from(address);
        blocked |= start <= old && old < end && old != relocated;
    }
    let request = Request { rva, raw, size, align, bss, pins: &pins };
    let previous = SectionState { out: 0, off, len: capacity, capacity, key: vec![] };
    // The suffix proof establishes this interval contract for the
    // retained lower and upper markers. They bound the bytes, not slack.
    let (lower, upper): (u64, u64) = kani::any();
    kani::assume(lower <= upper);
    let accepted = request.can_reuse(&previous, |at| {
        assert_eq!(u128::from(at), start);
        let offset = at - rva;
        lower <= offset && offset + size <= upper
    });
    let limit = u128::from(off) + u128::from(size);
    let fits = size <= capacity && start & (u128::from(align) - 1) == 0;
    let ordered = lower <= off && limit <= u128::from(upper);
    let backed = limit <= u128::from(raw);
    assert_eq!(accepted, fits && !blocked && ordered && (bss || backed));
    kani::cover!(accepted && !backed, "zero-fill can reuse a slot beyond file bytes");
    kani::cover!(
        accepted && !bss && limit == u128::from(raw) && capacity > size,
        "a file-backed section may have zero-filled slack"
    );
    kani::cover!(fits && ordered && backed && blocked, "a displaced pin alone prevents reuse");
    kani::cover!(fits && !ordered && backed && !blocked, "a suffix marker alone prevents reuse");
}
