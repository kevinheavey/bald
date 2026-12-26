use bald_pe_archive_names::{ArchiveNames, Hashed, HashedNames};
use std::borrow::Cow;

fn hashed(names: &[Vec<u8>]) -> HashedNames<'_> {
    names.iter().map(|name| (Cow::Borrowed(&name[..]), Hashed::new(name))).unzip()
}

/// One worker interns a batch in a single pass; several route it through
/// the shards. Both give the same IDs, buckets (so the same iteration
/// order, which entry inference reads), hashes and import names.
#[test]
fn one_worker_interns_as_the_batch_path_does() {
    let names: Vec<Vec<u8>> = (0..40_000)
        .map(|i| match i % 7 {
            0 => format!("__imp_f{}", i % 5_000).into_bytes(),
            1 => format!("seed{}", i % 300).into_bytes(),
            _ => format!("f{}", i % 23_000).into_bytes(),
        })
        .collect();
    let run = |threads: usize, lists: usize| {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
        bald_test_support_par::install(&pool, |par| {
            let mut table = ArchiveNames::default();
            for i in 0..300 {
                table.intern(format!("seed{i}").as_bytes());
            }
            let all = names.iter().map(|name| Cow::Borrowed(name.as_slice()));
            let ids = if lists == 0 {
                table.intern_all(par, all.collect())
            } else {
                // One long list, and many short or empty ones.
                let (long, short) = names.split_at(15_000);
                let short = (0..lists).map(|list| &short[25_000 * list / lists..25_000 * (list + 1) / lists]);
                let lists = [long].into_iter().chain(short).map(hashed).collect();
                table.intern_lists(par, lists)
            };
            let order: Vec<(usize, Vec<u8>)> = table.iter().map(|(id, name)| (id, name.to_vec())).collect();
            let imports: Vec<(usize, Vec<u8>)> = table.import_names().map(|(id, name)| (id, name.to_vec())).collect();
            (ids, order, table.hashes(), imports, table.symbol_count())
        })
    };
    for (one, four) in [(1, 0), (4, 70), (1, 70), (4, 30_000)].map(|(threads, lists)| (run(1, 0), run(threads, lists)))
    {
        assert_eq!(one.0, four.0, "IDs");
        assert_eq!(one.1, four.1, "iteration order");
        assert_eq!(one.2, four.2, "hashes");
        assert_eq!(one.3, four.3, "import names");
        assert_eq!(one.4, four.4);
    }
}

#[test]
fn batches_assign_serial_ids() {
    let name = |i: usize| format!("sym{}", (i * 7919) % 40_000).into_bytes();
    let mut serial = ArchiveNames::default();
    let mut batched = ArchiveNames::default();
    for i in 0..1000 {
        assert_eq!(serial.intern_owned(name(i)), batched.intern_owned(name(i)));
    }
    let batch: Vec<Vec<u8>> = (500..60_000).map(name).collect();
    let expected: Vec<usize> = batch.iter().map(|n| serial.intern(n)).collect();
    let owned = batch.into_iter().map(Cow::Owned).collect();
    assert_eq!(bald_test_support_par::par(|par| batched.intern_all(par, owned)), expected);
    assert_eq!(batched.symbol_count(), serial.symbol_count());
    for i in 0..70_000 {
        assert_eq!(batched.intern_owned(name(i)), serial.intern_owned(name(i)));
    }
}

#[test]
fn hashes_follow_ids_through_serial_and_batch_interning() {
    let serial: Vec<Vec<u8>> = (0..100).map(|i| format!("serial-{i}").into_bytes()).collect();
    let batch: Vec<Vec<u8>> = (0..40_000).map(|i| format!("batch-{}", i % 30_000).into_bytes()).collect();
    let mut names = ArchiveNames::default();
    for name in &serial {
        names.intern(name);
    }
    bald_test_support_par::par(|par| {
        names.intern_all(par, batch.iter().map(|name| std::borrow::Cow::Borrowed(name.as_slice())).collect())
    });
    for (id, name) in names.iter() {
        assert_eq!(names.hash_of(id), Some(bald_name_table::hash_slice(name)), "{id}");
    }
    assert_eq!(names.hash_of(names.symbol_count()), None);
}

#[test]
fn serial_and_parallel_batches_cache_import_names_once_with_final_ids() {
    let mut names = ArchiveNames::default();
    let seeded = names.intern(b"__imp_seeded");
    assert_eq!(names.intern(b"__imp_seeded"), seeded);
    let batch = (0..20_000)
        .map(|i| {
            Cow::Owned(if i % 997 == 0 {
                b"__imp_later".to_vec()
            } else if i % 991 == 0 {
                b"__imp_seeded".to_vec()
            } else {
                format!("ordinary{i}").into_bytes()
            })
        })
        .collect();
    bald_test_support_par::par(|par| names.intern_all(par, batch));
    let slots = names.import_names().map(|(id, name)| (id, name.to_vec())).collect::<Vec<_>>();
    assert_eq!(slots.len(), 2);
    for (id, name) in &slots {
        assert_eq!(names.lookup(name), Some(*id));
        assert_eq!(id & (1usize << 31), 0, "a pending batch ID cannot escape");
    }
    let aliases = bald_test_support_par::par(|par| names.import_aliases(par, &[]));
    for (slot, name) in slots {
        let public = names.lookup(&name[6..]).expect("bare names are interned before lazy references");
        assert!(aliases.contains(&(public, slot)));
    }
}
