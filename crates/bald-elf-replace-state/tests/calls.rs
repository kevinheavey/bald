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
    let mut proof = proof_with([(a, 7, 0, false), (a, 7, 0, false), (b, 7, 1, false)]);
    assert!(!proof.is_empty());
    assert!(Proof::default().is_empty());
    // A first call is told, with a group of its own.
    assert_eq!(Proof::default().changes(&[(a, 1)]).unwrap().0, [(0, 1, Some(a))]);
    assert!(Proof::default().changes(&[(a, -1)]).is_err());
    let (changes, turned) = proof.changes(&[(a, -1)]).unwrap();
    assert!(turned.is_empty());
    proof.apply(&changes);
    // b is the last caller: the target's binding turns, and is told.
    assert_eq!(proof.changes(&[(b, -1)]).unwrap().1, [(a, false), (b, false)]);
    assert!(proof.changes(&[(a, 1), (b, -1)]).unwrap().1.is_empty());
    let fixed = proof_with([(a, 7, 0, true)]);
    assert!(fixed.changes(&[(a, -1)]).is_ok());
    // A first call from b, which the fixed proof never saw, gets the
    // next group; applied, its source is one the proof knows.
    let mut fresh = fixed.clone();
    let (first, _) = fresh.changes(&[(b, 1)]).unwrap();
    assert_eq!(first, [(8, 1, Some(b))]);
    fresh.apply(&first);
    assert!(fresh.contains(&b) && fresh.changes(&[(b, -1)]).unwrap().1 == [(b, false)]);
}
#[test]
fn oversized_call_deltas_cannot_wrap_or_affect_a_retry() {
    let (a, b, fresh) = ((1, 2, 3), (4, 5, 6), (7, 8, 9));
    let mut proof = proof_with([(a, 7, 0, false), (b, 7, 1, false)]);
    let abandoned = proof.changes(&[(fresh, 1)]).unwrap();
    // Both additions would wrap to a positive delta in a release build.
    assert!(proof.changes(&[(a, i32::MIN), (a, -1)]).is_err());
    assert!(proof.changes(&[(a, i32::MIN), (b, -1)]).is_err());
    let retry = proof.changes(&[(fresh, 1)]).unwrap();
    assert_eq!(retry, abandoned);
    proof.apply(&retry.0);
    assert_eq!(proof.changes(&[(fresh, -1)]).unwrap().1, [(fresh, false)]);
}
