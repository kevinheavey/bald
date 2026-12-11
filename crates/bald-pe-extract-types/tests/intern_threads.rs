use bald_pe_extract_types::names::ArchiveNames;
use std::borrow::Cow;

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
    let run = |threads: usize| {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
        bald_test_support_par::install(&pool, |par| {
            let mut table = ArchiveNames::default();
            for i in 0..300 {
                table.intern(format!("seed{i}").as_bytes());
            }
            let ids = table.intern_all(par, names.iter().map(|name| Cow::Borrowed(name.as_slice())).collect());
            let order: Vec<(usize, Vec<u8>)> = table.iter().map(|(id, name)| (id, name.to_vec())).collect();
            let imports: Vec<(usize, Vec<u8>)> = table.import_names().map(|(id, name)| (id, name.to_vec())).collect();
            (ids, order, table.hashes(), imports, table.symbol_count())
        })
    };
    let (one, four) = (run(1), run(4));
    assert_eq!(one.0, four.0, "IDs");
    assert_eq!(one.1, four.1, "iteration order");
    assert_eq!(one.2, four.2, "hashes");
    assert_eq!(one.3, four.3, "import names");
    assert_eq!(one.4, four.4);
}
