//! The DBI contribution order DIA's address lookup relies on.
use bald_pdb_model::Contribution;
use bald_pdb_sections::sections::contributions;

/// DIA finds an address's module by a binary search that steps right past
/// an empty contribution, so empty ones must precede the sized one at their
/// offset, whatever their modules, as lld-link writes them.
#[test]
fn empty_contributions_precede_the_sized_one_at_their_offset() {
    let mut header = [0u8; 40];
    header[8..12].copy_from_slice(&0x100u32.to_le_bytes());
    let entry = |module, offset, size| Contribution {
        module,
        section: 1,
        offset,
        size,
        characteristics: 0xc000_0040,
        data_crc: 0,
    };
    let all = [entry(0, 0, 4), entry(2, 0, 0), entry(1, 4, 8), entry(1, 0, 0), entry(3, 4, 0)];
    let (_, order) = bald_test_support_par::par(|par| contributions(par, &all[..1], &all[1..], &header, 4)).unwrap();
    assert_eq!(order, [3, 1, 0, 4, 2]);
}
