use bald_elf_replace_state::calls::{self, Identity, Proof};

fn proof_with<const N: usize>(sources: [(Identity, u32, u32, bool); N]) -> Proof {
    let directory = tempfile::tempdir().unwrap();
    let cache = directory.path().join("link");
    calls::write(&cache, [7; 16], sources.into_iter());
    calls::read(&cache, &[7; 16]).unwrap()
}

#[test]
fn counted_alias_groups_preserve_survivors_and_fixed_local_policy() {
    let (a, b) = ((1, 2, 3), (4, 5, 6));
    let proof = proof_with([(a, 7, 0, false), (a, 7, 0, false), (b, 7, 1, false)]).session();
    assert!(!proof.proof().is_empty());
    assert!(Proof::default().is_empty());
    let (changes, turned) = proof.changes(&[(a, -1)]).unwrap();
    assert!(turned.is_empty());
    changes.accept().unwrap();
    let proof = proof.finish().unwrap().commit().session();
    // b is the last caller: the target's binding turns, and is told.
    assert_eq!(proof.changes(&[(b, -1)]).unwrap().1, [(a, false), (b, false)]);
    assert!(proof.changes(&[(a, 1), (b, -1)]).unwrap().1.is_empty());
    let fixed = proof_with([(a, 7, 0, true)]).session();
    assert!(fixed.changes(&[(a, -1)]).unwrap().1.is_empty());
    // A first call from b, which the fixed proof never saw, gets a new group.
    let (first, _) = fixed.changes(&[(b, 1)]).unwrap();
    assert!(first.first_calls().eq([b]));
    first.accept().unwrap();
    let fresh = fixed.finish().unwrap().commit().session();
    assert!(fresh.proof().contains(&b) && fresh.changes(&[(b, -1)]).unwrap().1 == [(b, false)]);
}

#[test]
fn oversized_call_deltas_cannot_wrap_or_affect_a_retry() {
    let (a, b, fresh) = ((1, 2, 3), (4, 5, 6), (7, 8, 9));
    let proof = proof_with([(a, 7, 0, false), (b, 7, 1, false)]).session();
    let abandoned = proof.changes(&[(fresh, 1)]).unwrap();
    // Both additions would wrap to a positive delta in a release build.
    assert!(proof.changes(&[(a, i32::MIN), (a, -1)]).is_err());
    assert!(proof.changes(&[(a, i32::MIN), (b, -1)]).is_err());
    let retry = proof.changes(&[(fresh, 1)]).unwrap();
    assert!(retry.0.first_calls().eq(abandoned.0.first_calls()));
    retry.0.accept().unwrap();
    let committed = proof.finish().unwrap().commit().session();
    assert_eq!(committed.changes(&[(fresh, -1)]).unwrap().1, [(fresh, false)]);
}

#[test]
fn retry_only_updates_the_successful_proof_once() {
    let (first, other) = (Proof::default().session(), Proof::default().session());
    let (a, b) = ((1, 2, 3), (4, 5, 6));
    assert!(first.changes(&[(a, -1)]).is_err());
    drop(first.changes(&[(a, 1)]).unwrap());
    first.changes(&[(b, 1)]).unwrap().0.accept().unwrap();
    assert!(first.changes(&[(a, 1)]).unwrap().0.accept().is_err());
    assert!(other.finish().is_none());
    let proof = first.finish().unwrap().commit().session();
    assert!(!proof.proof().contains(&a));
    assert_eq!(proof.changes(&[(b, -1)]).unwrap().1, [(b, false)]);
}

#[test]
fn proofs_distinguish_empty_stale_truncated_and_damaged() {
    let directory = tempfile::tempdir().unwrap();
    let cache = directory.path().join("link");
    let path = bald_input_cache_io::side_file(&cache, ".elf-hidden-calls");
    for proof in [Proof::default(), proof_with([((1, 2, 3), 4, 5, false)])] {
        proof.save(&cache, [7; 16]);
        assert_eq!(calls::read(&cache, &[7; 16]).unwrap(), proof);
        assert!(calls::read(&cache, &[8; 16]).is_err());
        let mut bytes = std::fs::read(&path).unwrap();
        std::fs::write(&path, &bytes[..bytes.len() - 1]).unwrap();
        assert!(calls::read(&cache, &[7; 16]).is_err());
        bytes[24] ^= 1;
        std::fs::write(&path, &bytes).unwrap();
        assert!(calls::read(&cache, &[7; 16]).is_err());
    }
}

#[test]
fn fresh_aliases_can_surround_an_existing_group_in_one_commit() {
    let (a, b, c) = ((1, 2, 3), (4, 5, 6), (7, 8, 9));
    let session = proof_with([(b, 7, 0, false)]).session();
    let (changes, turned) = session.changes(&[(c, 1), (b, -1), (a, 2)]).unwrap();
    assert!(changes.first_calls().eq([a, c]));
    assert_eq!(turned, [(b, false)]);
    changes.accept().unwrap();
    let proof = session.finish().unwrap().commit().session();
    assert_eq!(proof.changes(&[(a, -2), (b, 1), (c, -1)]).unwrap().1, [(b, true), (a, false), (c, false)]);
}
