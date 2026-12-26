#![cfg(windows)]
use bald_output_io::{OutputMode, OutputTransaction, write_file, write_pdb_artifact};

/// Read a file as CMake's `file(INSTALL)` opens it: that fails while anybody
/// has the file open for writing, as a link's early-exit worker could.
fn read_without_writers(path: &std::path::Path) -> Vec<u8> {
    use std::io::Read as _;
    use std::os::windows::fs::OpenOptionsExt as _;
    const FILE_SHARE_READ: u32 = 1;
    let mut bytes = Vec::new();
    let mut file = std::fs::File::options().read(true).share_mode(FILE_SHARE_READ).open(path).unwrap();
    file.read_to_end(&mut bytes).unwrap();
    bytes
}

/// The build is released between `publish` and `commit`: its next command must
/// not find the worker still writing. A rollback after it removes the file.
#[test]
fn a_published_pdb_has_no_writer() {
    bald_test_support_par::par(|par| {
        for size in [5 << 20, 80 << 20] {
            let directory = tempfile::tempdir().unwrap();
            let output = directory.path().join("output.pdb");
            let transaction = OutputTransaction::default();
            write_pdb_artifact(par, &output, size, &transaction, &mut |out| {
                out.fill(7);
                Ok(())
            })
            .unwrap();
            transaction.publish(par).unwrap();
            assert!(read_without_writers(&output) == vec![7; size]);
            transaction.rollback().unwrap();
            assert!(!output.exists());
        }
    });
}

/// The worker of a command-line link goes on after the build was released.
#[test]
fn a_committed_pdb_has_no_writer() {
    bald_test_support_par::par(|par| {
        let directory = tempfile::tempdir().unwrap();
        let output = directory.path().join("output.pdb");
        let transaction = OutputTransaction::default();
        write_pdb_artifact(par, &output, 5 << 20, &transaction, &mut |out| {
            out.fill(7);
            Ok(())
        })
        .unwrap();
        let _committed = transaction.commit(par).map_err(|failure| failure.error).unwrap();
        assert_eq!(read_without_writers(&output), vec![7; 5 << 20]);
        let modified = std::fs::metadata(&output).unwrap().modified().unwrap();
        bald_output_unmap::run_after_release(true);
        assert_eq!(read_without_writers(&output).len(), 5 << 20);
        assert_eq!(std::fs::metadata(&output).unwrap().modified().unwrap(), modified);
    });
}

#[test]
fn mapped_artifacts_are_readable_and_rollback_preserves_hardlink_peer() {
    bald_test_support_par::par(|par| {
        // Rewrite outputs as a host process does: a command-line link leaves a
        // view for the flush after the link, which would hold the file here.
        let _scope = bald_execution::Scope::enter(None).unwrap();
        let nonce = std::time::SystemTime::UNIX_EPOCH.elapsed().unwrap().as_nanos();
        let directory = std::env::temp_dir().join(format!("bald-pdb-map-{}-{nonce}", std::process::id()));
        std::fs::create_dir(&directory).unwrap();
        let peer = directory.join("peer.pdb");
        let output = directory.join("output.pdb");
        std::fs::write(&peer, b"previous pdb").unwrap();
        std::fs::hard_link(&peer, &output).unwrap();
        let mut bytes = vec![0u8; 64 * 1024 * 1024 + 117];
        for (i, byte) in bytes.iter_mut().enumerate() {
            *byte = (i as u8).wrapping_mul(37);
        }
        let magic = b"Microsoft C/C++ MSF 7.00";
        bytes[..magic.len()].copy_from_slice(magic);
        let transaction = OutputTransaction::default();
        assert!(
            bald_output_windows_map::local_mapping(
                &transaction.resolve(&output),
                &std::fs::File::open(&output).unwrap()
            ),
            "mapping regression requires local NTFS/ReFS temporary storage"
        );
        write_pdb_artifact(par, &output, bytes.len(), &transaction, &mut |out| {
            out.copy_from_slice(&bytes);
            Ok(())
        })
        .unwrap();
        transaction.publish(par).unwrap();
        assert_eq!(std::fs::read(&output).unwrap(), bytes);
        assert_eq!(std::fs::read(&peer).unwrap(), b"previous pdb");
        transaction.rollback().unwrap();
        assert_eq!(std::fs::read(&output).unwrap(), b"previous pdb");
        let transaction = OutputTransaction::default();
        write_file(par, &output, &bytes, &transaction, OutputMode::Regular).unwrap();
        transaction.publish(par).unwrap();
        assert_eq!(std::fs::read(&output).unwrap(), bytes);
        assert_eq!(std::fs::read(&peer).unwrap(), b"previous pdb");
        transaction.rollback().unwrap();
        assert_eq!(std::fs::read(&output).unwrap(), b"previous pdb");
        let transaction = OutputTransaction::default();
        assert!(
            write_pdb_artifact(par, &output, bytes.len(), &transaction, &mut |out| {
                out[..magic.len()].copy_from_slice(magic);
                anyhow::bail!("injected population failure")
            })
            .is_err()
        );
        transaction.rollback().unwrap();
        assert_eq!(std::fs::read(&output).unwrap(), b"previous pdb");
        assert_eq!(std::fs::read(&peer).unwrap(), b"previous pdb");
        // Reusing a single-link output must replace every byte and truncate
        // stale tails, including when both versions take the mapped path.
        std::fs::remove_file(&output).unwrap();
        let transaction = OutputTransaction::default();
        write_file(par, &output, &bytes, &transaction, OutputMode::Regular).unwrap();
        transaction.commit(par).unwrap();
        bytes.truncate(bytes.len() - 113);
        bytes.fill(0xa7);
        let transaction = OutputTransaction::default();
        write_file(par, &output, &bytes, &transaction, OutputMode::Regular).unwrap();
        transaction.commit(par).unwrap();
        assert_eq!(std::fs::read(&output).unwrap(), bytes);
        std::fs::remove_dir_all(directory).unwrap();
    });
}
