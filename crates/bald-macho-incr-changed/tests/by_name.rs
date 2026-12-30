use bald_macho_incr_changed::by_name::ByName;
use std::cell::Cell;

/// The scans that answer the first lookups and the index that answers the
/// rest agree on found, shared and missing names.
#[test]
fn scans_and_the_index_agree() {
    let names = ["a.o", "b.o", "a.o", "", "c.o", ""];
    let places = ByName::new(names.len(), |place| names[place]);
    for _ in 0..10 {
        assert_eq!((places.first("a.o"), places.only("a.o")), (Some(0), None));
        assert_eq!((places.first("b.o"), places.only("b.o")), (Some(1), Some(1)));
        assert_eq!((places.first("c.o"), places.only("c.o")), (Some(4), Some(4)));
        assert_eq!((places.first("d.o"), places.only("d.o")), (None, None));
        assert_eq!((places.first(""), places.only("")), (Some(3), None));
    }
}

/// Looking up every name reads each a bounded number of times.
#[test]
fn many_lookups_do_not_scan_for_each() {
    let names: Vec<String> = (0..2000).map(|index| format!("{index}.o")).collect();
    let reads = Cell::new(0);
    let places = ByName::new(names.len(), |place| {
        reads.set(reads.get() + 1);
        names[place].as_str()
    });
    for (place, name) in names.iter().enumerate() {
        assert_eq!(places.only(name), Some(place));
    }
    assert!(reads.get() <= 10 * names.len(), "{} names read for {} lookups", reads.get(), names.len());
}
