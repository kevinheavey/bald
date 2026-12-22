use bald_input_archive_index::catalog::Catalog;
use bald_par::ParIteratorExt;
use rayon::prelude::*;
use std::sync::Arc;

#[test]
fn gnu_indexes_have_one_ordered_snapshot_across_readers() {
    for width in [4, 8] {
        let mut body = vec![0; width * 5];
        body[width - 1] = 4;
        body.extend_from_slice(b"z\0\0z\0a\0padding");
        let indexes = Catalog::default();
        indexes.note_gnu("lib.a", &body, width == 8);
        let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
        bald_test_support_par::install(&pool, |par| {
            let snapshots: Vec<_> = par.into_iter(0..32).map_par(|par, _| indexes.get(par, "lib.a").unwrap()).collect();
            let first = &snapshots[0];
            assert!(snapshots.iter().all(|names| Arc::ptr_eq(names, first)));
            assert_eq!(first.as_slice(), [b"z", b"z", b"a"]);
            assert_eq!(first[0].as_ptr(), body[width * 5..].as_ptr());

            indexes.note_bsd("lib.a", vec![b"", b"x", b"x"]);
            assert_eq!(indexes.get(par, "lib.a").unwrap().as_slice(), [b"x", b"x"]);
            assert_eq!(first.as_slice(), [b"z", b"z", b"a"]);
        });
    }
}

#[test]
fn absent_malformed_and_empty_indexes_are_distinct() {
    let indexes = Catalog::default();
    indexes.note_gnu("bad.a", &[0, 0, 0, 1, 0, 0, 0, 0, b'x'], false);
    indexes.note_gnu("empty.a", &[0; 4], false);
    bald_test_support_par::par(|par| {
        assert!(indexes.get(par, "missing.a").is_none());
        for _ in 0..2 {
            assert!(indexes.get(par, "bad.a").is_none());
            assert!(indexes.get(par, "empty.a").unwrap().is_empty());
        }
    });
}
