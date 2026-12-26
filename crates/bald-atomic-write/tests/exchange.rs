use bald_atomic_write::replace_with_exchange;
#[cfg(unix)]
use std::io::Read as _;
use std::io::{self, Write as _};
use std::path::Path;

fn publish(path: &Path, bytes: &[u8]) -> io::Result<()> {
    replace_with_exchange(path, |file| file.write_all(bytes))
}

#[cfg(unix)]
#[test]
fn replacement_preserves_old_readers_and_hard_link_peers() {
    use std::os::unix::fs::MetadataExt as _;
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("cache");
    let peer = directory.path().join("peer");
    std::fs::write(&path, b"previous complete image").unwrap();
    std::fs::hard_link(&path, &peer).unwrap();
    let mut old = std::fs::File::open(&path).unwrap();
    publish(&path, b"next complete cache image").unwrap();
    let mut retained = Vec::new();
    old.read_to_end(&mut retained).unwrap();
    assert_eq!(retained, b"previous complete image");
    assert_eq!(std::fs::read(peer).unwrap(), retained);
    assert_eq!(std::fs::read(&path).unwrap(), b"next complete cache image");
    assert_ne!(old.metadata().unwrap().ino(), std::fs::metadata(path).unwrap().ino());
    assert_eq!(std::fs::read_dir(directory.path()).unwrap().count(), 2);
}

#[test]
fn concurrent_readers_always_observe_complete_images() {
    for replace in [publish, bald_atomic_write::replace] {
        race_reader(replace);
    }
}

fn race_reader(publish: fn(&Path, &[u8]) -> io::Result<()>) {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("cache");
    publish(&path, &[3; 8192]).unwrap();
    // A two-thread barrier: each arrives, then waits for both.
    let (arrived, both) = (bald_par::Mutex::new(0u32), bald_par::Condvar::new());
    let start = || {
        arrived.with(|count| *count += 1);
        both.notify_all();
        both.wait_while(&arrived, |count| *count < 2, |_| ());
    };
    std::thread::scope(|scope| {
        let reader = scope.spawn(|| {
            start();
            let mut complete = 0;
            for _ in 0..1000 {
                let bytes = match std::fs::read(&path) {
                    // Windows refuses to open a file that is being replaced (a
                    // pending deletion is reported as access denied). A relink
                    // then has no cache: that costs time and reads no torn image.
                    Err(error) if cfg!(windows) && error.kind() == io::ErrorKind::PermissionDenied => continue,
                    result => result.unwrap(),
                };
                complete += 1;
                assert_eq!(bytes.len(), 8192);
                assert!(matches!(bytes[0], 3 | 7));
                assert!(bytes.iter().all(|&byte| byte == bytes[0]));
            }
            assert!(complete > 0, "no image could be read");
        });
        start();
        for generation in 0..100 {
            publish(&path, &[if generation % 2 == 0 { 7 } else { 3 }; 8192]).unwrap();
        }
        reader.join().unwrap();
    });
    assert_eq!(std::fs::read_dir(directory.path()).unwrap().count(), 1);
}

#[test]
fn failed_writers_preserve_the_destination_and_remove_the_temporary() {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("cache");
    std::fs::write(&path, b"previous").unwrap();
    let result = replace_with_exchange(&path, |file| {
        file.write_all(b"incomplete")?;
        Err(io::Error::other("failed preparation"))
    });
    assert!(result.is_err());
    assert_eq!(std::fs::read(path).unwrap(), b"previous");
    assert_eq!(std::fs::read_dir(directory.path()).unwrap().count(), 1);
}

#[test]
fn a_directory_destination_stays_in_place() {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("cache");
    std::fs::create_dir(&path).unwrap();
    std::fs::write(path.join("marker"), b"directory contents").unwrap();
    assert!(publish(&path, b"new image").is_err());
    assert_eq!(std::fs::read(path.join("marker")).unwrap(), b"directory contents");
    assert_eq!(std::fs::read_dir(directory.path()).unwrap().count(), 1);
}
