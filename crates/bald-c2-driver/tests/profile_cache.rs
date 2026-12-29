use bald_c2_driver::profile::cache::Cache;
use bald_pdb_msf_file::write::build_msf_with_block_size;
use std::fs;
use std::path::Path;

fn database(counts: &[u8]) -> Vec<u8> {
    let mut streams = vec![Vec::new(); 13];
    streams[1] = vec![1; 28];
    streams[9] = counts.to_vec();
    bald_test_support_par::par(|par| build_msf_with_block_size(par, &streams, 4096).unwrap())
}

fn cache(dir: &Path) -> Box<Cache> {
    let base = dir.join("state");
    Cache::new(&dir.join("app.exe"), dir.join("app.pgd"), Some(base.to_str().unwrap()))
}

fn publish(dir: &Path, key: u8, bytes: &[u8]) {
    let mut entry = cache(dir);
    assert_eq!(entry.lookup(&[key; 16]).unwrap(), [0]);
    entry.finish(&mut Some(bytes.to_vec())).unwrap();
}

#[test]
fn bind_to_the_database_left_by_c2_and_verify_its_contents() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let pgd = dir.join("app.pgd");
    let mut data = vec![1; 300_000];
    fs::write(&pgd, database(&data)).unwrap();
    let mut entry = cache(dir);
    assert_eq!(entry.lookup(&[7; 16]).unwrap(), [0]);
    data[281_000] = 2;
    fs::write(&pgd, database(&data)).unwrap();
    entry.finish(&mut Some(b"object".to_vec())).unwrap();
    let mut entry = cache(dir);
    assert_eq!(entry.lookup(&[7; 16]).unwrap(), [1]);
    assert!(entry.lookup(&[7; 16]).is_err());
    let mut object = None;
    entry.finish(&mut object).unwrap();
    assert_eq!(object.unwrap(), b"object");
    assert_eq!(cache(dir).lookup(&[8; 16]).unwrap(), [0]);
    let before = fs::metadata(&pgd).unwrap().modified().unwrap();
    data[281_000] = 1;
    fs::write(&pgd, database(&data)).unwrap();
    fs::File::options().write(true).open(&pgd).unwrap().set_modified(before).unwrap();
    assert_eq!(cache(dir).lookup(&[7; 16]).unwrap(), [0]);
    fs::remove_file(pgd).unwrap();
    assert_eq!(cache(dir).lookup(&[7; 16]).unwrap(), [0]);
}

#[test]
fn cache_ignores_msf_layout_and_age_but_checks_identity_and_profile_data() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let pgd = dir.join("app.pgd");
    fs::write(&pgd, database(b"counts")).unwrap();
    publish(dir, 1, b"code");
    let mut streams = vec![Vec::new(); 13];
    streams[1] = vec![1; 28];
    streams[1][8] += 1;
    streams[9] = b"counts".to_vec();
    let check = |streams: &[Vec<u8>]| {
        let data = bald_test_support_par::par(|par| build_msf_with_block_size(par, streams, 512).unwrap());
        fs::write(&pgd, data).unwrap();
        cache(dir).lookup(&[1; 16]).unwrap()
    };
    assert_eq!(check(&streams), [1]);
    streams[1][12] += 1;
    assert_eq!(check(&streams), [0]);
    streams[1][12] -= 1;
    streams[9][0] += 1;
    assert_eq!(check(&streams), [0]);
    streams[9][0] -= 1;
    streams[12].push(7);
    assert_eq!(check(&streams), [0]);
}

#[test]
fn selection_can_finish_while_c2_holds_the_database() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let pgd = dir.join("app.pgd");
    fs::write(&pgd, database(b"counts")).unwrap();
    publish(dir, 1, b"code");
    let mut entry = cache(dir);
    // Simulate exclusive access on hosts without Windows file sharing.
    fs::rename(pgd, dir.join("in-use.pgd")).unwrap();
    assert_eq!(entry.lookup(&[1; 16]).unwrap(), [1]);
    assert_eq!(cache(dir).lookup(&[1; 16]).unwrap(), [0]);
}

#[test]
fn damaged_objects_miss_and_are_replaced_after_generation() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    fs::write(dir.join("app.pgd"), database(b"counts")).unwrap();
    let path = dir.join("state.pgo");
    publish(dir, 1, b"code");
    let mut damaged = fs::read(&path).unwrap();
    *damaged.last_mut().unwrap() ^= 1;
    fs::write(&path, &damaged).unwrap();
    assert_eq!(cache(dir).lookup(&[1; 16]).unwrap(), [0]);
    fs::write(&path, &damaged[..10]).unwrap();
    publish(dir, 1, b"fresh");
    let mut hit = cache(dir);
    assert_eq!(hit.lookup(&[1; 16]).unwrap(), [1]);
    assert!(hit.finish(&mut Some(vec![1])).is_err());
    fs::write(&path, b"unrelated data").unwrap();
    publish(dir, 1, b"another");
    assert_eq!(fs::read(path).unwrap(), b"unrelated data");
}

#[test]
fn no_selection_or_no_object_cannot_publish() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    fs::write(dir.join("app.pgd"), database(b"counts")).unwrap();
    cache(dir).finish(&mut Some(vec![1])).unwrap();
    let mut miss = cache(dir);
    assert!(miss.lookup(&[1; 15]).is_err());
    assert_eq!(miss.lookup(&[1; 16]).unwrap(), [0]);
    miss.finish(&mut None).unwrap();
    assert!(!dir.join("state.pgo").exists());
}

#[test]
fn incremental_state_requires_the_same_mode_path_and_contents() {
    use bald_c2_driver::profile::cache::incremental_digest;
    let dir = tempfile::tempdir().unwrap();
    let a = dir.path().join("a.pgd");
    let b = dir.path().join("b.pgd");
    fs::write(&a, database(b"counts")).unwrap();
    fs::copy(&a, &b).unwrap();
    let key = incremental_digest(b'o', &a).unwrap();
    assert_eq!(key, incremental_digest(b'o', &a).unwrap());
    assert_ne!(key, incremental_digest(b'a', &a).unwrap());
    assert_ne!(key, incremental_digest(b'o', &b).unwrap());
    fs::write(&a, database(b"edited")).unwrap();
    assert_ne!(key, incremental_digest(b'o', &a).unwrap());
}

#[test]
fn debug_owners_are_bound_to_the_cached_object() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(dir.join("app.pgd"), database(b"counts")).unwrap();
    let mut entry = cache(dir);
    assert_eq!(entry.lookup(&[4; 16]).unwrap(), [0]);
    entry.finish_with_owners(&mut Some(vec![1, 2, 3]), &mut vec![4, 5]).unwrap();
    let mut entry = cache(dir);
    assert_eq!(entry.lookup(&[4; 16]).unwrap(), [1]);
    let (mut object, mut owners) = (None, Vec::new());
    entry.finish_with_owners(&mut object, &mut owners).unwrap();
    assert_eq!(object, Some(vec![1, 2, 3]));
    assert_eq!(owners, [4, 5]);
    let path = dir.join("state.pgo");
    let original = fs::read(&path).unwrap();
    for at in [56, original.len() - 1] {
        let mut data = original.clone();
        data[at] ^= 1;
        fs::write(&path, data).unwrap();
        assert_eq!(cache(dir).lookup(&[4; 16]).unwrap(), [0]);
    }
}

#[test]
fn ordinary_full_links_restore_debug_ownership_without_a_pgd() {
    let dir = tempfile::tempdir().unwrap();
    let base = dir.path().join("app");
    let open = || Cache::open(&base, None, Some(base.to_str().unwrap()));
    let mut cold = open();
    assert_eq!(cold.lookup(&[4; 16]).unwrap(), [0]);
    cold.finish_with_owners(&mut Some(vec![3; 48]), &mut vec![1; 12]).unwrap();
    assert!(!base.with_extension("pgo").exists());
    let mut warm = open();
    assert_eq!(warm.lookup(&[4; 16]).unwrap(), [1]);
    let (mut object, mut owners) = (None, vec![]);
    warm.finish_with_owners(&mut object, &mut owners).unwrap();
    assert_eq!(object.unwrap(), [3; 48]);
    assert_eq!(owners, [1; 12]);
    assert_eq!(open().lookup(&[5; 16]).unwrap(), [0]);
}
