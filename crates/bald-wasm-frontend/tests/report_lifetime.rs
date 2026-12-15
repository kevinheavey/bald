use bald_wasm_options::{Options, ReportBatch};

#[test]
fn cloned_options_can_write_in_parallel_but_cannot_delay_or_reopen_commit() {
    let directory = tempfile::tempdir().unwrap();
    let (a, b) = (directory.path().join("a"), directory.path().join("b"));
    let batch = ReportBatch::default();
    let opts = Options { report_writer: Some(batch.writer()), ..Options::default() };
    let other = opts.clone();
    bald_test_support_par::par(|par| {
        let (left, right) =
            par.join(|par| opts.write_report(par, &a, b"left"), |par| other.write_report(par, &b, b"right"));
        left.unwrap();
        right.unwrap();
        let transaction = batch.finish().unwrap();
        assert!(other.write_report(par, &a, b"late").is_err());
        transaction.commit(par).unwrap();
    });
    assert_eq!(std::fs::read(a).unwrap(), b"left");
    assert_eq!(std::fs::read(b).unwrap(), b"right");
}

#[test]
fn abandoning_reports_rolls_back_even_when_a_writer_survives() {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("report");
    let batch = ReportBatch::default();
    let opts = Options { report_writer: Some(batch.writer()), ..Options::default() };
    bald_test_support_par::par(|par| {
        opts.write_report(par, &path, b"unfinished").unwrap();
        drop(batch);
        assert!(opts.write_report(par, &path, b"late").is_err());
    });
    assert!(!path.exists());
}
