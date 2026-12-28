use bald_c2_driver::profile::cache::Cache;
use std::fs;
use std::path::Path;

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
    fs::write(&pgd, &data).unwrap();
    let mut entry = cache(dir);
    assert_eq!(entry.lookup(&[7; 16]).unwrap(), [0]);
    data[281_000] = 2;
    fs::write(&pgd, &data).unwrap();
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
    fs::write(&pgd, &data).unwrap();
    fs::File::options().write(true).open(&pgd).unwrap().set_modified(before).unwrap();
    assert_eq!(cache(dir).lookup(&[7; 16]).unwrap(), [0]);
    fs::remove_file(pgd).unwrap();
    assert_eq!(cache(dir).lookup(&[7; 16]).unwrap(), [0]);
}

#[test]
fn damaged_objects_miss_and_are_replaced_after_generation() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    fs::write(dir.join("app.pgd"), b"counts").unwrap();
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
    fs::write(dir.join("app.pgd"), b"counts").unwrap();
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
    fs::write(&a, b"counts").unwrap();
    fs::copy(&a, &b).unwrap();
    let key = incremental_digest(b'o', &a).unwrap();
    assert_eq!(key, incremental_digest(b'o', &a).unwrap());
    assert_ne!(key, incremental_digest(b'a', &a).unwrap());
    assert_ne!(key, incremental_digest(b'o', &b).unwrap());
    fs::write(&a, b"edited").unwrap();
    assert_ne!(key, incremental_digest(b'o', &a).unwrap());
}
