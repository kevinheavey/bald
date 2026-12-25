//! Alone in its process, whose address space it limits.
#![cfg(target_os = "linux")]
use bald_output_early_map::pdb::PdbOutput;
use bald_output_io::OutputTransaction;
use rustix::process::{Resource, Rlimit, setrlimit};

/// The mapping a stream ends with is of 16 GiB: under `ulimit -v`, a PDB
/// failed there with its pieces already written, and was left empty.
#[test]
fn a_pdb_that_cannot_be_mapped_is_written_whole() {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("out.pdb");
    let limit = Some(8 << 30);
    setrlimit(Resource::As, Rlimit { current: limit, maximum: limit }).unwrap();
    bald_test_support_par::par(|par| {
        let transaction = OutputTransaction::default();
        let output = PdbOutput::new(&path, &transaction);
        output.stream(par, 100, &mut |stream| assert!(stream.is_none()));
        let mut populate = |bytes: &mut [u8]| {
            bytes.fill(7);
            Ok(())
        };
        output.write(par, 100, &mut populate).unwrap();
        assert!(transaction.commit(par).is_ok());
    });
    assert_eq!(std::fs::read(&path).unwrap(), [7; 100]);
}
