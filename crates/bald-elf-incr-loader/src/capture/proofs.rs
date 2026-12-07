use super::{CapturedSite, RelaIndex, RelaRun};

#[kani::proof]
fn reserving_a_run_is_exact_or_leaves_the_cursor_untouched() {
    let start: u64 = kani::any();
    let count: usize = kani::any();
    let mut cursor = start;
    let run = RelaRun::take(&mut cursor, count);
    let end = u128::from(start) + 24 * count as u128;
    assert_eq!(run.is_some(), end <= u128::from(u64::MAX));
    assert_eq!(cursor, u64::try_from(end).unwrap_or(start));

    if let Some(run) = run {
        let index: usize = kani::any();
        let offset = run.offset(RelaIndex(index));
        assert_eq!(offset.is_some(), index < count);
        if let Some(offset) = offset {
            assert_eq!(u128::from(offset), u128::from(start) + 24 * index as u128);
            assert!(offset >= start && offset.checked_add(24).unwrap() <= cursor);
        }
    }
}

#[kani::proof]
fn a_later_inputs_row_matches_its_position_in_the_concatenated_table() {
    let start: u64 = kani::any();
    let (first, second, index): (usize, usize, usize) = kani::any();
    let mut cursor = start;
    let Some(_) = RelaRun::take(&mut cursor, first) else { return };
    let boundary = cursor;
    let Some(run) = RelaRun::take(&mut cursor, second) else { return };
    if let Some(offset) = run.offset(RelaIndex(index)) {
        let global_index = first as u128 + index as u128;
        assert_eq!(u128::from(offset), u128::from(start) + 24 * global_index);
        assert!(boundary <= offset && offset + 24 <= cursor);
        kani::cover!(first > 0 && index > 0, "row follows both an earlier input and another row in this input");
    }
}

#[kani::proof]
#[kani::unwind(10)]
fn encoded_site_names_its_exact_row_in_the_output() {
    use crate::{Site, View};

    let start: u64 = kani::any();
    let count: usize = kani::any();
    let mut cursor = start;
    let Some(run) = RelaRun::take(&mut cursor, count) else { return };
    let (section, ordinal, address): (u32, u32, u64) = kani::any();
    let index: Option<usize> = kani::any();
    let encoded = run.encode(vec![CapturedSite { section, ordinal, address, row: index.map(RelaIndex) }]);
    assert_eq!(encoded.is_some(), address <= u64::MAX - 8 && index.is_none_or(|i| i < count));
    if let Some(bytes) = encoded {
        let row = index.map(|i| u64::try_from(u128::from(start) + 24 * i as u128).unwrap());
        assert_eq!(View::parse(&bytes).unwrap().get(section, ordinal), Some(Site { section, ordinal, address, row }));
    }
}
