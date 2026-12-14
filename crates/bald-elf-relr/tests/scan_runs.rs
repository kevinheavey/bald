use bald_elf_relr::{WordSize, encode};

#[test]
fn long_equal_runs_leave_the_next_site_for_the_right_window() {
    for (width, size) in [(4u64, WordSize::Four), (8, WordSize::Eight)] {
        let slots = 8 * width - 1;
        let base = 2;
        let last = base + slots * width;
        let next = last + width;
        let residue = next + 2;
        for count in [65_536, 65_537] {
            // Cross the pair boundary in both directions. The first bitmap
            // must contain both endpoints regardless of duplicate count.
            let mut sites = vec![base; count];
            // A unique first slot exposes any overrun of the literal scan.
            sites.push(base + width);
            sites.extend(std::iter::repeat_n(base + 2 * width, count));
            sites.extend([last, next, residue, residue + width]);
            assert_eq!(encode(&mut sites, size), [base, (1 << slots) | 7, 3, residue, 3]);
        }
    }
}
