// GNU PR 26907. Both allocated sections begin at the same address
// inside a page or at its start. Either one can appear first in script order.
// A retained empty NOBITS precedes the file range and shares its LOAD only inside a page.
#[kani::proof]
#[kani::unwind(5)]
fn retained_empty_bss_shares_the_file_load() {
    use super::{LoadTail, Paging, SHF_EXECINSTR, SHF_WRITE, SegmentRules};
    let base: u64 = kani::any();
    let page = 1u64 << (kani::any::<u8>() & 63);
    let aligned = base & (page - 1) == 0;
    let size: u64 = kani::any();
    kani::assume(size > 0 && base <= u64::MAX - size);
    let flags = || SHF_ALLOC | (kani::any::<u64>() & (super::SHF_WRITE | super::SHF_EXECINSTR));
    let reverse: bool = kani::any();
    let members = [section(b"", flags(), SHT_NOBITS, 0, 1, base), section(b"", flags(), SHT_PROGBITS, size, 1, base)];
    let mut order = [(0, usize::from(reverse)), (1, usize::from(!reverse))];
    super::sort_for_loads(&mut order, &members);
    let first = &members[order[0].1];
    let next = &members[order[1].1];
    let rules = SegmentRules { paging: Paging::Demand, lld: None, separate_code: kani::any() };
    let pages = bald_arithmetic::Pow2Alignment::new(page).unwrap();
    let tail = LoadTail {
        last: Some((first.lma.get(), first.addr, first.size, !first.is_nobits())),
        writable: first.flags & SHF_WRITE != 0,
        executable: first.flags & SHF_EXECINSTR != 0,
        lead_perm: first.perm_for(false),
    };
    let (split, shared) =
        super::load_boundary(tail, (next, !next.is_nobits()), pages, rules, false, false, || unreachable!());
    if aligned {
        assert!(split);
    } else {
        assert!(!split);
    }
    assert!(order == [(usize::from(reverse), 0), (usize::from(!reverse), 1)]);
    assert!(shared != aligned);
    kani::cover!(aligned && base != 0 && page > 1, "empty BSS starts a page");
    kani::cover!(!aligned && page == 1 << 63, "inside the largest page");
    kani::cover!(reverse, "empty BSS moved before data");
    kani::cover!(!reverse && size > 4096, "data spans pages");
    kani::cover!(page == 4096 && base % 4096 == 4095 && size == 1, "last byte on page");
    kani::cover!(
        !aligned && members[0].flags != members[1].flags && rules.separate_code,
        "same page with differing permissions"
    );
}
