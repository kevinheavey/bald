use super::{Catalog, LazySym, RawInput, capture};
use crate::{Insertion, Part, names};
use bald_input_types::MemberUnit;

fn member<'a>(name: &'a str, syms: &'a [LazySym<'a>]) -> MemberUnit<'a> {
    MemberUnit {
        grouped: false.into(),
        has_deplibs: false,
        name,
        archive_name_len: 0,
        rank: 0,
        read_until: 0.into(),
        data: &[],
        symbols: bald_input_types::MemberSymbols::checked(syms, &[]),
    }
}

#[test]
fn deferred_batches_match_eager_archive_names() {
    let prefix = member("first", &[LazySym::Def(b"prefix")]);
    let left = member("second", &[LazySym::WeakUndef(b"filtered"), LazySym::StrongDef(b"one")]);
    let right = member("third", &[LazySym::Common(b"two"), LazySym::StrongUndef(b"absent"), LazySym::Def(b"one")]);
    let inputs = [&prefix, &left, &right].map(RawInput::Member);
    for workers in [1, 4] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        bald_test_support_par::install(&pool, |par| {
            let indexes = Catalog::default();
            let eager = names(par, &indexes, &inputs);
            assert_eq!(eager.names.len(), 4);
            for separate in [false, true] {
                let mut batch = capture(par, &indexes, &inputs);
                let mut pending = batch.deferred.split_off(1);
                batch.materialize(par, &[]);
                assert_eq!(batch.names.len(), 1);
                if separate {
                    batch.deferred.push(pending.remove(0));
                    batch.materialize(par, &[]);
                    assert_eq!(batch.names.len(), 2);
                }
                batch.deferred = pending;
                batch.materialize(par, &[]);
                assert!(batch.deferred.is_empty());
                assert_eq!(batch.names.len(), eager.names.len());
                for (&(pos, bytes, kind, meta), expected) in batch.names.iter().zip(&eager.names) {
                    assert_eq!((pos, bytes, kind), (expected.0, expected.1, expected.2));
                    assert!(kind == Insertion::Lazy && meta.is_none());
                }
                assert_eq!(batch.parts.len(), 3);
                for (part, expected) in batch.parts.iter().zip([0..1, 1..2, 2..4]) {
                    assert!(matches!(part, Part::Names(span, 0) if *span == expected));
                }
            }
        });
    }
}

#[test]
fn captured_archive_survives_replacement_and_crosses_parallel_part_boundaries() {
    let n = crate::NAMES_PER_PART * 2 + 3;
    let mut body = vec![0; 4 * (n + 1)];
    body[..4].copy_from_slice(&u32::try_from(n).unwrap().to_be_bytes());
    for i in 0..n {
        body.extend_from_slice(&[b'a' + (i % 26) as u8, 0]);
    }
    let mut left = member("lib.a(left.o)", &[LazySym::Def(b"unused")]);
    let mut right = member("lib.a(right.o)", &[LazySym::Def(b"unused")]);
    left.archive_name_len = 5;
    right.archive_name_len = 5;
    let plain = member("plain", &[LazySym::Def(b"plain")]);
    let inputs = [&left, &plain, &right].map(RawInput::Member);
    for workers in [1, 4] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        bald_test_support_par::install(&pool, |par| {
            let indexes = Catalog::default();
            indexes.note_gnu("lib.a", &body, false);
            let eager = names(par, &indexes, &inputs);
            let mut captured = capture(par, &indexes, &inputs);
            indexes.note_bsd("lib.a", vec![b"replacement"]);
            drop(indexes);
            captured.materialize(par, &[]);
            for batch in [eager, captured] {
                assert_eq!(batch.names.len(), n + 1);
                assert_eq!(batch.parts.len(), 4);
                for (i, &(pos, name, kind, meta)) in batch.names[..n].iter().enumerate() {
                    assert_eq!((pos, kind), (0, Insertion::Lazy));
                    assert!(meta.is_none());
                    assert_eq!(name, [b'a' + (i % 26) as u8]);
                }
                assert_eq!(batch.names[n].0, 1);
                assert_eq!(batch.names[n].1, b"plain");
            }
        });
    }
}
