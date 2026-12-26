use bald_input_cache_format::PeRevision;
use bald_pe_incremental::incremental::{bind_revision, finish_snapshot_digest, recorded_revision};

#[test]
fn latest_revision_replaces_the_original_generation() {
    let mut image = [0; 80];
    image[..8].copy_from_slice(b"BPEPATCH");
    for revision in [[0; 16], [1; 16], [2; 16]] {
        bind_revision(&mut image, PeRevision(revision)).unwrap();
        assert_eq!(recorded_revision(&image), Some(PeRevision(revision)));
        assert_eq!(image[64..80], revision);
    }
    assert_ne!(recorded_revision(&image), Some(PeRevision([1; 16])));
    assert_eq!(recorded_revision(&image[..79]), None);
}

#[test]
fn sealing_covers_the_final_revision_and_digest() {
    let mut snapshot = vec![0; 88];
    snapshot[..8].copy_from_slice(b"BPEPATCH");
    for revision in [[1; 16], [2; 16]] {
        bind_revision(&mut snapshot, PeRevision(revision)).unwrap();
        snapshot = finish_snapshot_digest(snapshot, [5; 16]);
        assert_eq!(recorded_revision(&snapshot), Some(PeRevision(revision)));
        assert_eq!(snapshot[48..64], [5; 16]);
        assert_eq!(snapshot[8..24], twox_hash::XxHash3_128::oneshot_with_seed(0, &snapshot[24..]).to_le_bytes());
    }
}

#[test]
fn unprovable_archive_selection_declines_without_reporting_a_corrupt_snapshot() {
    use bald_cache_codec::{write_blob, write_usize};
    use bald_pe_incremental::incremental::prepare;
    use std::collections::BTreeMap;

    for (digest, bytes) in [([0; 16], b"!<arch>\n".as_slice()), ([1; 16], b"broken"), ([1; 16], b"!<arch>\n")] {
        let mut snapshot = vec![0; 88];
        snapshot[..8].copy_from_slice(b"BPEPATCH");
        snapshot[24..32].copy_from_slice(&u64::MAX.to_le_bytes());
        write_usize(&mut snapshot, 1);
        write_blob(&mut snapshot, b"changed.lib");
        snapshot.extend_from_slice(&digest);
        write_usize(&mut snapshot, 0);
        let snapshot = finish_snapshot_digest(snapshot, [0; 16]);
        let changed = BTreeMap::from([(String::from("changed.lib"), bytes)]);
        #[expect(clippy::disallowed_methods, reason = "the test starts a new patch attempt here")]
        let miss = bald_par::Par::enter(|par| prepare(par, &snapshot, &changed, &[])).err().unwrap();
        assert_eq!(miss.cause, bald_relink_reason::Cause::ArchiveMayReselect);
        assert_eq!(miss.reason, "changed.lib may now select different members");
    }
}

#[test]
fn an_input_without_a_geometry_or_placement_proof_still_requires_a_full_link() {
    use bald_cache_codec::{write_blob, write_usize};
    use bald_pe_incremental::incremental::prepare;
    use std::collections::BTreeMap;

    let mut snapshot = vec![0; 88];
    snapshot[..8].copy_from_slice(b"BPEPATCH");
    snapshot[24..32].copy_from_slice(&u64::MAX.to_le_bytes());
    write_usize(&mut snapshot, 0); // archives
    write_usize(&mut snapshot, 1); // objects
    write_blob(&mut snapshot, b"cold.obj");
    write_usize(&mut snapshot, 0); // visible module
    snapshot.extend_from_slice(&[0; 48]); // old digest, geometry, fingerprint
    for _ in 0..3 {
        write_usize(&mut snapshot, 0); // slots, debug ranges, broad record
    }
    write_usize(&mut snapshot, 0); // imports
    snapshot.extend_from_slice(&[0; 16]); // GUID policy
    let snapshot = finish_snapshot_digest(snapshot, [0; 16]);
    let mut object = [0; 60];
    object[..4].copy_from_slice(&[0x64, 0x86, 1, 0]);
    object[20..25].copy_from_slice(b".text");
    let changed = BTreeMap::from([(String::from("cold.obj"), object)]);
    #[expect(clippy::disallowed_methods, reason = "the test starts a new patch attempt here")]
    let miss = bald_par::Par::enter(|par| prepare(par, &snapshot, &changed, &[])).err().unwrap();
    assert_eq!(miss.reason, "cold.obj has no patch record yet; this link records it");
    assert_eq!(miss.changed, ["cold.obj"]);
}
