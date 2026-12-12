use bald_output_io::{OutputTransaction, write_artifact};
use bald_par::Mutex;
use std::sync::Arc;

// Using a transaction after commit or rollback no longer compiles; see the
// `compile_fail` examples on `OutputTransaction`.

#[test]
fn rollback_cancels_and_drops_callbacks() {
    let transaction = OutputTransaction::default();
    let effects = Arc::new(Mutex::new(Vec::new()));
    let resource = Arc::new(());
    let weak = Arc::downgrade(&resource);
    let output_effects = effects.clone();
    transaction.after_publish(
        move |_| {
            drop(resource);
            output_effects.with(|v| v.push(1));
        },
        || panic!("an effect that never ran is not retracted"),
    );
    transaction.rollback().unwrap();
    assert!(weak.upgrade().is_none(), "cancellation must release queued resources");
    assert!(effects.with(|v| v.is_empty()));
}

#[test]
fn publish_drains_callbacks_once_and_commit_runs_later_ones() {
    bald_test_support_par::par(|par| {
        let directory = tempfile::tempdir().unwrap();
        let output = directory.path().join("image");
        std::fs::write(&output, b"prior").unwrap();
        let transaction = OutputTransaction::default();
        transaction.reuse_in_place_only_when_unused();
        write_artifact(par, &output, b"new generation", &transaction).unwrap();
        let observations = Arc::new(Mutex::new(Vec::new()));
        let observed = observations.clone();
        let published = output.clone();
        transaction.after_publish(
            move |_| observed.with(|v| v.push(std::fs::read(published).unwrap())),
            || panic!("committed effects are not retracted"),
        );
        transaction.publish(par).unwrap();
        transaction.publish(par).unwrap();
        assert_eq!(observations.with(|v| v.clone()), [b"new generation".to_vec()]);
        let observed = observations.clone();
        transaction.after_publish(
            move |_| observed.with(|v| v.push(b"second".to_vec())),
            || panic!("committed effects are not retracted"),
        );
        transaction.commit(par).unwrap();
        assert_eq!(observations.with(|v| v.len()), 2);
        assert_eq!(std::fs::read(output).unwrap(), b"new generation");
    });
}

#[test]
fn failed_publication_then_rollback_does_not_execute_deferred_effects() {
    bald_test_support_par::par(|par| {
        let directory = tempfile::tempdir().unwrap();
        let output = directory.path().join("image");
        let transaction = OutputTransaction::default();
        transaction.reuse_in_place_only_when_unused();
        write_artifact(par, &output, b"unpublished", &transaction).unwrap();
        let working = transaction.resolve(&output).into_owned();
        assert_ne!(working, output);
        std::fs::remove_file(working).unwrap();
        let effects = Arc::new(Mutex::new(0));
        let recorded = effects.clone();
        transaction.after_publish(move |_| recorded.with(|v| *v += 1), || {});
        assert!(transaction.publish(par).is_err());
        let _ = transaction.rollback();
        assert_eq!(effects.with(|v| *v), 0);
        assert!(!output.exists());
        // A new invocation can publish successfully after the failed invocation.
        let next = OutputTransaction::default();
        write_artifact(par, &output, b"complete", &next).unwrap();
        next.commit(par).unwrap();
        assert_eq!(std::fs::read(output).unwrap(), b"complete");
    });
}

#[test]
fn a_failed_commit_returns_the_open_transaction_for_rollback() {
    bald_test_support_par::par(|par| {
        let directory = tempfile::tempdir().unwrap();
        let output = directory.path().join("image");
        std::fs::write(&output, b"sentinel").unwrap();
        let transaction = OutputTransaction::default();
        transaction.reuse_in_place_only_when_unused();
        write_artifact(par, &output, b"unpublished", &transaction).unwrap();
        std::fs::remove_file(transaction.resolve(&output)).unwrap();
        let Err(failure) = transaction.commit(par) else { panic!("commit published a torn generation") };
        failure.transaction.rollback().unwrap();
        assert_eq!(std::fs::read(output).unwrap(), b"sentinel");
    });
}
