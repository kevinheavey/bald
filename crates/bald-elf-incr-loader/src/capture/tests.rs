use super::{RelaIndex, RelaRun};
use crate::{LoaderSite, encode};

fn site<Row>(ordinal: u32, row: Option<Row>) -> LoaderSite<Row> {
    LoaderSite { section: 1, ordinal, address: 0x1000, row }
}

#[test]
fn placed_sites_keep_the_existing_sorted_wire_format() {
    let mut cursor = 17;
    RelaRun::take(&mut cursor, 3).unwrap();
    let run = RelaRun::take(&mut cursor, 4).unwrap();
    let placed = run.encode(vec![site(7, Some(RelaIndex(3))), site(2, None), site(5, Some(RelaIndex(0)))]).unwrap();
    let mut legacy = b"BCETLDRS".to_vec();
    legacy.extend_from_slice(&3u64.to_le_bytes());
    for (ordinal, offset) in [(2u32, u64::MAX), (5, 89), (7, 161)] {
        legacy.extend_from_slice(&1u32.to_le_bytes());
        legacy.extend_from_slice(&ordinal.to_le_bytes());
        legacy.extend_from_slice(&0x1000u64.to_le_bytes());
        legacy.extend_from_slice(&offset.to_le_bytes());
    }
    assert_eq!(placed, legacy);
    assert_eq!(encode(vec![site(2, None), site(5, Some(89)), site(7, Some(161))]).unwrap(), legacy);
    assert!(run.encode(vec![site(2, None), site(5, Some(RelaIndex(4)))]).is_none());
    assert!(run.encode(vec![site(7, None), site(7, Some(RelaIndex(0)))]).is_none());
}
