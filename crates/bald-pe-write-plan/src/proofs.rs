#[kani::proof]
#[kani::unwind(4)]
fn earliest_numbered_section() {
    let rows: [(u64, u64, u16); 3] = kani::any();
    let query: u64 = kani::any();
    let sections = rows.map(|(rva, size, number)| super::OutSec {
        number: std::num::NonZeroU16::new(number),
        rva,
        size,
        name: Vec::new(),
        chars: 0,
        align: 1,
        file_off: 0,
        has_raw: false,
        initialized_size: None,
    });
    let result = super::section_at_rva(&sections, query).map(|x| x.index());
    let contains = |(base, size, n): (u64, u64, u16)| {
        n != 0 && base <= query && u128::from(query) < u128::from(base) + u128::from(size)
    };
    if let Some(i) = result {
        assert!(contains(rows[i]));
    }
    for (j, row) in rows.into_iter().enumerate() {
        if contains(row) {
            let i = result.unwrap();
            assert!((rows[i].0, i) <= (row.0, j));
        }
    }
    kani::cover!(result == Some(1) && contains(rows[2]) && rows[1].0 == rows[2].0, "equal starts");
}
