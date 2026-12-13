use super::{LazySym, LinkStorage, RawInput, capture};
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
            let storage = LinkStorage::new();
            let eager = names(par, &storage, &inputs);
            assert_eq!(eager.names.len(), 4);
            for separate in [false, true] {
                let mut batch = capture(par, &storage, &inputs);
                let mut pending = batch.deferred.split_off(1);
                batch.materialize(par, &storage, &[]);
                assert_eq!(batch.names.len(), 1);
                if separate {
                    batch.deferred.push(pending.remove(0));
                    batch.materialize(par, &storage, &[]);
                    assert_eq!(batch.names.len(), 2);
                }
                batch.deferred = pending;
                batch.materialize(par, &storage, &[]);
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
