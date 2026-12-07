//! Compare the cached loader-site directory with a linear lookup over at
//! most three ELF input relocation keys, including arbitrary truncated bytes.
#![cfg(kani)]
use bald_elf_incr_loader::{Site, View};

#[derive(Clone, Copy, kani::Arbitrary)]
struct Record {
    section: u32,
    ordinal: u32,
    address: u64,
    row: u64,
}

impl Record {
    fn key(self) -> u64 {
        (u64::from(self.section) << 32) | u64::from(self.ordinal)
    }

    fn site(self) -> Site {
        Site {
            section: self.section,
            ordinal: self.ordinal,
            address: self.address,
            row: (self.row != u64::MAX).then_some(self.row),
        }
    }
}

#[kani::proof]
#[kani::unwind(9)]
fn parse_and_lookup_match_a_linear_directory() {
    let records: [Record; 3] = kani::any();
    let length: usize = kani::any();
    let count: u64 = kani::any();
    let magic: [u8; 8] = kani::any();
    let mut image = [0u8; 16 + 3 * 24];
    kani::assume(length <= image.len());
    image[..8].copy_from_slice(&magic);
    image[8..16].copy_from_slice(&count.to_le_bytes());
    let (section, ordinal): (u32, u32) = kani::any();
    let mut expected = None;
    let mut valid = magic == *b"BCETLDRS" && length as u128 == 16 + 24 * u128::from(count);
    for (i, record) in records.iter().enumerate() {
        let start = 16 + 24 * i;
        image[start..start + 4].copy_from_slice(&record.section.to_le_bytes());
        image[start + 4..start + 8].copy_from_slice(&record.ordinal.to_le_bytes());
        image[start + 8..start + 16].copy_from_slice(&record.address.to_le_bytes());
        image[start + 16..start + 24].copy_from_slice(&record.row.to_le_bytes());
        if (i as u64) < count {
            valid &= record.address <= u64::MAX - 8 && (record.row == u64::MAX || record.row <= u64::MAX - 24);
            valid &= i == 0 || records[i - 1].key() < record.key();
            if (record.section, record.ordinal) == (section, ordinal) {
                expected = Some(record.site());
            }
        }
    }
    let parsed = View::parse(&image[..length]);
    assert_eq!(parsed.is_some(), valid);
    if let Some(view) = parsed {
        assert_eq!(view.get(section, ordinal), expected);
        kani::cover!(count == 3 && expected.is_some(), "three-entry directory returns a matching relocation");
        kani::cover!(count == 3 && expected.is_none(), "three-entry directory rejects a missing relocation");
    }
}
