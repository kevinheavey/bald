use bald_output_gdb_units::{DebugSections, Tables, reuse, shared_abbrevs, unit_ranges, units};

/// A DWARF 4 unit whose root, abbreviation 1, has a low and a high PC.
fn unit(info: &mut Vec<u8>, abbrev: usize, low: u64) {
    let mut body = 4u16.to_le_bytes().to_vec();
    body.extend((abbrev as u32).to_le_bytes());
    body.extend([8, 1]);
    body.extend(low.to_le_bytes());
    body.extend(16u32.to_le_bytes());
    info.extend((body.len() as u32).to_le_bytes());
    info.extend(body);
}

fn root(abbrev: &mut Vec<u8>) {
    abbrev.extend([1, 0x11, 0, 0x11, 1, 0x12, 6, 0, 0]);
}

#[test]
fn a_shared_table_gives_each_unit_the_ranges_its_own_parse_gives() {
    // Alone, shared, malformed (it ends inside a declaration).
    let mut abbrev = Vec::new();
    root(&mut abbrev);
    abbrev.push(0);
    let shared = abbrev.len();
    root(&mut abbrev);
    abbrev.push(0);
    let malformed = abbrev.len();
    root(&mut abbrev);
    abbrev.extend([2, 0x34]);
    let mut info = Vec::new();
    for (i, offset) in [0, shared, shared, 0, shared, malformed, malformed, shared, shared].into_iter().enumerate() {
        unit(&mut info, offset, 0x1000 * (i as u64 + 1));
    }
    let sections = DebugSections { info: &info, abbrev: &abbrev, ..DebugSections::default() };
    let units = units::<false>(sections.info, sections.endian).unwrap();
    assert_eq!(shared_abbrevs(&units), [shared as u64, malformed as u64]);
    let tables = Tables::of(&units);
    for unit in &units {
        let own = unit_ranges(&sections, unit).map_err(|error| error.to_string());
        assert_eq!(own.is_ok(), unit.abbrev_offset != malformed as u64);
        assert_eq!(reuse::ranges(&sections, unit, &tables, None).map_err(|error| error.to_string()), own);
    }
}

#[test]
fn thousands_of_units_share_one_large_table() {
    let mut abbrev = Vec::new();
    root(&mut abbrev);
    for code in 2..50_000u32 {
        abbrev.extend([code as u8 & 127 | 128, (code >> 7) as u8 & 127 | 128, (code >> 14) as u8, 0x34, 0, 3, 8, 0, 0]);
    }
    abbrev.push(0);
    let mut info = Vec::new();
    for i in 1..=50_000 {
        unit(&mut info, 0, 0x100 * i);
    }
    let sections = DebugSections { info: &info, abbrev: &abbrev, ..DebugSections::default() };
    let units = units::<false>(sections.info, sections.endian).unwrap();
    let tables = Tables::of(&units);
    for (unit, i) in units.iter().zip(1..) {
        let low = 0x100 * i;
        assert_eq!(reuse::ranges(&sections, unit, &tables, None).unwrap(), [(low, low + 16)]);
    }
}
