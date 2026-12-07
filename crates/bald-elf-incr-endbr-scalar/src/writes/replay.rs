//! Exhaust the relative placement and order of four scalar relocations in a
//! small image. A fresh link writes whole fields in input order. An incremental
//! repair may write only the bytes that still belong to each original field.
use super::Writes;
use crate::coverage::survivors;
use bald_elf_types::{R_X86_64_64, R_X86_64_NONE, R_X86_64_PC32};

#[derive(Clone, Copy, Debug)]
struct Field {
    start: usize,
    width: usize,
}

impl Field {
    fn record(self) -> [u8; 24] {
        let kind = match self.width {
            0 => R_X86_64_NONE,
            4 => R_X86_64_PC32,
            8 => R_X86_64_64,
            _ => unreachable!(),
        };
        let mut row = [0; 24];
        row[..8].copy_from_slice(&(self.start as u64).to_le_bytes());
        row[8..12].copy_from_slice(&kind.to_le_bytes());
        row
    }
}

fn check(fields: [Field; 4]) {
    let rows = fields.map(Field::record);
    let masks = survivors(rows.as_flattened()).unwrap();
    let mut image = [0u8; 20];
    let mut fresh = image;
    // Distinct bytes identify both the source record and the lane within it.
    let old: [[u8; 8]; 4] = std::array::from_fn(|i| std::array::from_fn(|j| (1 + i * 8 + j) as u8));
    let new = old.map(|word| word.map(|b| b | 0x80));
    for (i, f) in fields.iter().enumerate() {
        let range = f.start..f.start + f.width;
        image[range.clone()].copy_from_slice(&old[i][..f.width]);
        fresh[range].copy_from_slice(&new[i][..f.width]);
    }

    let mut pending = Vec::new();
    for (i, f) in fields.iter().enumerate() {
        let stored = &image[f.start..f.start + f.width];
        assert_eq!(u16::from(masks[i]) >> f.width, 0);
        Writes::fragments(f.start as u64, masks[i], stored, old[i], new[i])
            .unwrap_or_else(|| panic!("survivor mask names a stale byte: {fields:?}"))
            .append(&mut pending);
    }
    let mut touched = [false; 20];
    for write in pending {
        let start = write.output_offset as usize;
        let end = start + usize::from(write.width);
        for byte in &mut touched[start..end] {
            assert!(!*byte, "two repairs claim the same output byte: {fields:?}");
            *byte = true;
        }
        image[start..end].copy_from_slice(&write.value.to_le_bytes()[..usize::from(write.width)]);
    }
    assert_eq!(image, fresh, "{fields:?}");
}

#[test]
fn repairs_match_fresh_writes_for_all_four_record_placements() {
    // 27^4 ordered tables: one no-op or either width at any start in 0..=12.
    let mut choices = vec![Field { start: 0, width: 0 }];
    for start in 0..=12 {
        choices.extend([Field { start, width: 4 }, Field { start, width: 8 }]);
    }
    for &a in &choices {
        for &b in &choices {
            for &c in &choices {
                for &d in &choices {
                    check([a, b, c, d]);
                }
            }
        }
    }
}
