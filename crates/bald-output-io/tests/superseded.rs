use bald_output_io::{OutputTransaction, write_artifact, write_failure_report};
use std::io::Write;

#[test]
fn cleanup_leaves_replaced_predecessors_alone() {
    bald_test_support_par::par(|par| {
        for replace in [false, true] {
            let directory = tempfile::tempdir().unwrap();
            let output = directory.path().join("output");
            std::fs::write(&output, b"old").unwrap();
            let transaction = OutputTransaction::default();
            write_artifact(par, &output, b"new", &transaction).unwrap();
            let committed = transaction.commit(par).unwrap();
            let backup =
                std::fs::read_dir(directory.path()).unwrap().map(|e| e.unwrap().path()).find(|p| p != &output).unwrap();
            if replace {
                std::fs::rename(&backup, directory.path().join("saved")).unwrap();
                std::fs::write(&backup, b"unrelated").unwrap();
            }
            let pending = committed.take_superseded();
            assert_eq!(pending.is_empty(), replace);
            if replace {
                assert_eq!(std::fs::read(&backup).unwrap(), b"unrelated");
            } else {
                assert_eq!(pending, [backup]);
            }
            assert_eq!(std::fs::read(&output).unwrap(), b"new");
        }
    });
}

#[test]
fn rollback_checks_predecessor_ownership_for_reports_and_artifacts() {
    bald_test_support_par::par(|par| {
        for report in [true, false] {
            for (moved, replaced) in [(false, false), (true, false), (true, true)] {
                let directory = tempfile::tempdir().unwrap();
                let output = directory.path().join("output");
                std::fs::write(&output, b"old").unwrap();
                let transaction = OutputTransaction::default();
                if report {
                    write_failure_report(par, &output, &transaction, |out| Ok(out.write_all(b"new")?)).unwrap();
                } else {
                    write_artifact(par, &output, b"new", &transaction).unwrap();
                }
                transaction.publish(par).unwrap();
                let backup = std::fs::read_dir(directory.path())
                    .unwrap()
                    .map(|e| e.unwrap().path())
                    .find(|p| p != &output)
                    .unwrap();
                let saved = directory.path().join("saved");
                if moved {
                    // Keep the original inode alive so its identity cannot be reused.
                    std::fs::rename(&backup, &saved).unwrap();
                }
                if replaced {
                    std::fs::write(&backup, b"unrelated").unwrap();
                }
                let result = transaction.rollback();
                if !report && moved {
                    assert!(result.unwrap_err().to_string().contains("saved entry changed"));
                    assert!(!output.try_exists().unwrap());
                } else {
                    result.unwrap();
                    assert_eq!(std::fs::read(&output).unwrap(), if report { b"new" } else { b"old" });
                }
                if moved {
                    assert_eq!(std::fs::read(&saved).unwrap(), b"old");
                }
                if replaced {
                    assert_eq!(std::fs::read(&backup).unwrap(), b"unrelated");
                } else {
                    assert!(!backup.try_exists().unwrap());
                }
            }
        }
    });
}
