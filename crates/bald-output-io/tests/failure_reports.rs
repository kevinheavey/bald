use bald_output_io::{OutputTransaction, write_artifact, write_failure_report};
use std::io::Write;

#[test]
fn a_report_must_flush_before_it_can_survive_rollback() {
    bald_test_support_par::par(|par| {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("why");
        std::fs::write(&path, "previous").unwrap();
        let transaction = OutputTransaction::default();
        let result = write_failure_report(par, &path, &transaction, |out| {
            out.write_all(b"incomplete")?;
            // Force the buffered write to fail during the final flush.
            *out.get_mut() = std::fs::File::open(transaction.resolve(&path))?;
            Ok(())
        });
        assert!(result.is_err());
        assert!(transaction.publish(par).is_err());
        transaction.rollback().unwrap();
        assert_eq!(std::fs::read(path).unwrap(), b"previous");
    });
}

#[test]
fn a_failed_render_cannot_publish_a_partial_report() {
    bald_test_support_par::par(|par| {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("why");
        let transaction = OutputTransaction::default();
        let result = write_failure_report(par, &path, &transaction, |out| {
            out.write_all(b"partial")?;
            anyhow::bail!("render failed")
        });
        assert!(result.is_err());
        transaction.rollback().unwrap();
        assert!(!path.exists());
    });
}

#[test]
fn a_refused_report_is_not_retained_even_without_publish() {
    bald_test_support_par::par(|par| {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("why");
        std::fs::write(&path, "input").unwrap();
        let transaction = OutputTransaction::default().with_artifact_check(Box::new(|_, _, _| anyhow::bail!("input")));
        assert!(write_failure_report(par, &path, &transaction, |out| Ok(out.write_all(b"new")?)).is_err());
        transaction.rollback().unwrap();
        assert_eq!(std::fs::read(path).unwrap(), b"input");
    });
}

#[test]
fn later_refusal_revokes_only_the_rejected_reports() {
    bald_test_support_par::par(|par| {
        let dir = tempfile::tempdir().unwrap();
        let image = dir.path().join("image");
        let path = dir.path().join("why");
        let approved = dir.path().join("approved");
        std::fs::write(&path, "input").unwrap();
        let transaction = OutputTransaction::default().with_artifact_check(Box::new(|_, path, publishing| {
            if publishing && !path.ends_with("approved") {
                anyhow::bail!("refused");
            }
            Ok(())
        }));
        // A sibling fails the final checks first. The report is also refused.
        write_artifact(par, &image, b"image", &transaction).unwrap();
        for report in [&path, &approved] {
            write_failure_report(par, report, &transaction, |out| Ok(out.write_all(b"report")?)).unwrap();
        }
        assert!(transaction.publish(par).is_err());
        transaction.rollback().unwrap();
        assert_eq!(std::fs::read(path).unwrap(), b"input");
        assert_eq!(std::fs::read(approved).unwrap(), b"report");
        assert!(!image.exists());
    });
}
