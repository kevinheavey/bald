use bald_pe_incremental::incremental::{
    Revision, bind_revision, finish_snapshot_digest, recorded_generation, recorded_revision,
};

#[test]
fn latest_revision_replaces_the_original_generation() {
    let mut image = [0; 80];
    image[..8].copy_from_slice(b"BPEPATCH");
    for revision in [[0; 16], [1; 16], [2; 16]] {
        bind_revision(&mut image, revision).unwrap();
        assert_eq!(recorded_revision(&image), Some(Revision::new(revision)));
        assert_eq!(recorded_generation(&image), Some(revision));
    }
    assert_ne!(recorded_revision(&image), Some(Revision::new([1; 16])));
    assert_eq!(recorded_revision(&image[..79]), None);
}

#[test]
fn sealing_covers_the_final_revision_and_digest() {
    let mut snapshot = vec![0; 88];
    snapshot[..8].copy_from_slice(b"BPEPATCH");
    for revision in [[1; 16], [2; 16]] {
        bind_revision(&mut snapshot, revision).unwrap();
        snapshot = finish_snapshot_digest(snapshot, [5; 16]);
        assert_eq!(recorded_revision(&snapshot), Some(Revision::new(revision)));
        assert_eq!(snapshot[48..64], [5; 16]);
        assert_eq!(snapshot[8..24], twox_hash::XxHash3_128::oneshot_with_seed(0, &snapshot[24..]).to_le_bytes());
    }
}
