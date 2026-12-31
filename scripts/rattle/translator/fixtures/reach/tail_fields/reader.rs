use holder::Parcel;
use std::cell::Cell;

#[inline(never)]
pub fn read(log: &Cell<usize>, names: Vec<u32>, pick: Option<u32>) -> Option<(Vec<u32>, u32)> {
    let parcel = Parcel::new(log, names);
    match pick {
        Some(tag) if tag != 0 => Some((parcel.names, tag)),
        _ => None,
    }
}

#[test]
fn order_and_ownership() {
    for tag in [None, Some(0), Some(8)] {
        let log = Cell::new(0);
        let names = vec![3, 5, 7];
        let pointer = names.as_ptr();
        let selected = read(&log, names, tag);
        assert_eq!(log.get(), 12);
        if tag == Some(8) {
            let (moved, value) = selected.unwrap();
            assert_eq!(moved.as_ptr(), pointer);
            assert_eq!(value, 8);
            assert_eq!(moved, vec![3, 5, 7]);
        } else {
            assert!(selected.is_none());
        }
    }
}
