use super::{Relocations, absolute_pair, rewritten};
fn pair<A: bald_elf_ppc64::Abi>(offset: u64) {
    let mut raw = [0u8; 48];
    let (sym, other): (u32, u32) = kani::any();
    let (ha, lo, toc, adjacent, addends): (bool, bool, bool, bool, bool) = kani::any();
    let put = |buf: &mut [u8], at: usize, v: u64| buf[at..at + 8].copy_from_slice(&v.to_ne_bytes());
    put(&mut raw, 0, offset);
    put(&mut raw, 8, (u64::from(sym) << 32) | if ha { 252 } else { 0 });
    put(&mut raw, 24, offset + if adjacent { 4 } else { 8 });
    put(&mut raw, 32, (u64::from(other) << 32) | if lo { 250 } else { 0 });
    put(&mut raw, 40, if addends { 4 } else { 0 });
    let rows = Relocations::Full(bald_reloc_records::rela_records(&raw).unwrap());
    let (a, b): (u32, u32) = kani::any();
    let mut words = [0; 8];
    super::write32::<A>(&mut words, 0, a);
    super::write32::<A>(&mut words, 4, b);
    let expected = ha
        && lo
        && toc
        && sym == other
        && adjacent
        && addends
        && matches!(a >> 16, 0x3c4c | 0x3c40)
        && b >> 16 == 0x3842;
    let is_toc = |s| toc && s == sym;
    assert_eq!(rewritten::<A>(&words, rows, 1, is_toc), expected);
    assert_eq!(absolute_pair::<A>(&mut words, rows, 1, is_toc), expected);
    assert_eq!(super::read32::<A>(&words, 0), a);
    for _ in 0..2 {
        assert_eq!(absolute_pair::<A>(&mut words, rows, 0, is_toc), expected);
        assert_eq!(super::read32::<A>(&words, 0), if expected { 0x3c400000 | (a & 65535) } else { a });
        assert_eq!(super::read32::<A>(&words, 4), b);
    }
    kani::cover!(expected && a >> 16 == 0x3c4c, "rewrite both endian forms");
}
#[kani::proof]
#[kani::unwind(3)]
fn toc_rewrite_agrees_at_both_halves() {
    if kani::any() { pair::<bald_elf_ppc64::V2>(0) } else { pair::<bald_elf_ppc64::V2Be>(2) }
}
