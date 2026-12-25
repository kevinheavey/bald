#![cfg(target_os = "linux")]
use bald_output_early_map::stream::FileStream;
use bald_pdb_model::{OutputBytes, OutputPiece, OutputStream as _};
use std::sync::Arc;

#[test]
fn a_file_gets_every_piece_and_the_first_error() {
    let output = tempfile::NamedTempFile::new().unwrap();
    let stream = FileStream::new(output.reopen().unwrap()).unwrap();
    let shared: Arc<Vec<u8>> = Arc::new((0..100).collect());
    stream.write(OutputPiece { bytes: OutputBytes::Shared(shared.clone()), parts: vec![(50..100, 0)] }, false);
    stream.write(OutputPiece { bytes: OutputBytes::Owned(vec![7; 9]), parts: vec![(0..4, 50), (4..9, 60)] }, true);
    assert!(stream.finish(usize::MAX).unwrap().is_empty());
    let expected = [&shared[50..], &[7; 4], &[0; 6], &[7; 5]].concat();
    assert_eq!(std::fs::read(output.path()).unwrap(), expected);

    let stream = FileStream::new(std::fs::File::open(output.path()).unwrap()).unwrap();
    for _ in 0..3 {
        stream.write(OutputPiece { bytes: OutputBytes::Owned(vec![1]), parts: vec![(0..1, 0)] }, true);
    }
    assert!(stream.finish(usize::MAX).is_err());
}
