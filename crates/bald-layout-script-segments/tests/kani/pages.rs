// Check the size gate before section work, then feed its result to the
// production GNU demand-paged boundary. For two ordered file bytes with
// matching permissions and no other split cause, only a whole skipped
// page can start another LOAD. Page indices avoid wrapping round-up.
#[kani::proof]
#[kani::unwind(3)]
fn script_page_admission_and_load_gap_agree_with_page_indices() {
    use super::{LoadTail, SegmentRules, load_boundary, script_pages};

    let page: u64 = kani::any();
    let admitted = script_pages(page);
    let valid = page != 0 && page & page.wrapping_sub(1) == 0;
    assert!(admitted.is_ok() == valid);
    let Ok(pages) = admitted else {
        assert!(admitted.err() == Some(page));
        kani::cover!(page == 0, "zero page");
        kani::cover!(page > 1 && page % 2 == 0, "even non-power of two");
        kani::cover!(page > 1 && page % 2 == 1, "odd non-power of two");
        return;
    };
    assert!(pages.get() == page);
    let first: u64 = kani::any();
    let next: u64 = kani::any();
    kani::assume(first < next);
    let member = section(b"", SHF_ALLOC, SHT_PROGBITS, 1, 1, next);
    let tail =
        LoadTail { last: Some((first, first, 1, true)), writable: false, executable: false, lead_perm: super::PF_R };
    let rules = SegmentRules::gnu(false);
    let (split, shared) = load_boundary(tail, (&member, true), pages, rules, false, false, || unreachable!());
    let shift = page.trailing_zeros();
    let distance = (next >> shift) - (first >> shift);
    assert!(shared == (distance == 0));
    assert!(split == (distance > 1));
    kani::cover!(page == 1 && split, "unit page gap");
    kani::cover!(page == 4096 && shared && first != 0, "same ordinary page");
    kani::cover!(page == 4096 && distance == 1, "adjacent pages");
    kani::cover!(page == 1 << 63 && next == u64::MAX && distance == 1, "next boundary wraps");
}
