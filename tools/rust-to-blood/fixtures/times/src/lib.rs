//! Times, permissions, links, open options and the text of a command.
#![cfg(test)]

use std::fs::{self, File, OpenOptions, Permissions};
use std::io::{ErrorKind, Read, Seek, SeekFrom, Write};
use std::os::unix::fs::{FileExt, MetadataExt, OpenOptionsExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

const SHORT: Duration = Duration::from_millis(25);
const START: SystemTime = UNIX_EPOCH;

/// The trailing zeros of a time, as a file system that counts in ticks leaves them.
fn tick(since: Duration) -> Duration {
    match since.subsec_nanos() {
        0 if since.as_secs().is_multiple_of(2) => Duration::from_secs(2),
        0 => Duration::from_secs(1),
        n if n.is_multiple_of(10_000_000) => Duration::from_millis(10),
        _ => Duration::ZERO,
    }
}

fn recent(changed: SystemTime, now: SystemTime) -> bool {
    let since = changed.duration_since(START);
    now.duration_since(changed).map_or(true, |age| age < tick(since.unwrap_or_default()) + SHORT)
}

fn changed_at(m: &fs::Metadata) -> Option<SystemTime> {
    let seconds = u64::try_from(m.ctime()).ok()?;
    let nanos = u32::try_from(m.ctime_nsec()).ok()?;
    UNIX_EPOCH.checked_add(Duration::new(seconds, nanos))
}

fn modified_ns(m: &fs::Metadata) -> i128 {
    i128::from(m.mtime()) * 1_000_000_000 + i128::from(m.mtime_nsec())
}

#[test]
fn durations() {
    let d = Duration::new(3, 1_500_000_007);
    assert_eq!((d.as_secs(), d.subsec_nanos(), d.subsec_millis(), d.subsec_micros()), (4, 500_000_007, 500, 500_000));
    assert_eq!((d.as_nanos(), d.as_micros(), d.as_millis()), (4_500_000_007, 4_500_000, 4_500));
    assert_eq!(Duration::from_nanos(1500), Duration::from_micros(1) + Duration::from_nanos(500));
    assert_eq!(d - Duration::from_secs(4), Duration::from_nanos(500_000_007));
    assert_eq!(SHORT * 4, Duration::from_millis(100));
    assert_eq!(SHORT / 5, Duration::from_millis(5));
    assert_eq!(SHORT.saturating_sub(d), Duration::ZERO);
    assert_eq!(d.checked_sub(SHORT).map(|d| d.as_nanos()), Some(4_475_000_007));
    assert!(SHORT.checked_sub(d).is_none() && Duration::default().is_zero() && !SHORT.is_zero());
    let mut sum = SHORT;
    sum += SHORT;
    assert_eq!(sum, Duration::from_millis(50));
    let mut shown = String::new();
    for ns in [0, 1, 999, 1000, 1500, 1_000_000, 1_234_567, 2_000_000, 1_500_000_000, 61_000_000_001] {
        shown.push_str(&format!("{:?} ", Duration::from_nanos(ns)));
    }
    assert_eq!(shown, "0ns 1ns 999ns 1µs 1.5µs 1ms 1.234567ms 2ms 1.5s 61.000000001s ");
}

#[test]
#[should_panic(expected = "overflow when subtracting durations")]
fn a_negative_duration() {
    let d = std::hint::black_box(SHORT);
    let _ = std::hint::black_box(d - Duration::from_secs(1));
}

#[test]
fn clocks() {
    let began = Instant::now();
    let later = Instant::now();
    assert!(later >= began && later - began == later.duration_since(began));
    assert_eq!(began.saturating_duration_since(began), Duration::ZERO);
    assert!(began.elapsed() < Duration::from_secs(1000));
    let now = SystemTime::now();
    assert!(now.duration_since(UNIX_EPOCH).unwrap().as_secs() > 1_700_000_000);
    assert!(UNIX_EPOCH.elapsed().map(|d| d.as_nanos()).unwrap_or(0) > 1_700_000_000_000_000_000);
    let ahead = now.duration_since(now + SHORT).unwrap_err();
    assert_eq!(ahead.duration(), SHORT);
    assert_eq!(ahead.to_string(), "second time provided was later than self");
    assert_eq!(format!("{ahead:?}"), "SystemTimeError(25ms)");
    assert!(recent(now, now) && recent(now, now + Duration::from_nanos(24_999_999)));
    let old = START + Duration::from_nanos(1_000_000_001);
    assert!(!recent(old, old + SHORT) && recent(START, START + Duration::from_secs(2)));
    assert_eq!((now - SHORT).duration_since(now).unwrap_or_else(|e| e.duration() * 2), SHORT * 2);
}

#[test]
fn numbers_of_a_file() {
    let dir = tempfile::tempdir().unwrap();
    let (a, b, link) = (dir.path().join("a"), dir.path().join("b"), dir.path().join("link"));
    fs::write(&a, b"some text").unwrap();
    fs::hard_link(&a, &b).unwrap();
    std::os::unix::fs::symlink("a", &link).unwrap();
    let (first, second) = (fs::metadata(&a).unwrap(), fs::metadata(&b).unwrap());
    assert_eq!((first.ino(), first.dev(), first.nlink()), (second.ino(), second.dev(), 2));
    assert_eq!((first.size(), first.mode() & 0o170000), (9, 0o100000));
    assert!(recent(changed_at(&first).unwrap(), changed_at(&second).unwrap()));
    let own = fs::symlink_metadata(&link).unwrap();
    assert!(own.file_type().is_symlink() && own.ino() != first.ino() && own.len() == 1);
    assert!(link.symlink_metadata().unwrap().is_symlink());
    assert_eq!(fs::metadata(&link).unwrap().ino(), first.ino());
    let gone = dir.path().join("gone");
    assert_eq!(fs::symlink_metadata(&gone).unwrap_err().kind(), ErrorKind::NotFound);
    assert_eq!(fs::hard_link(&a, &b).unwrap_err().kind(), ErrorKind::AlreadyExists);
    assert_eq!(fs::hard_link(&gone, &b).unwrap_err().raw_os_error(), Some(2));
}

#[test]
fn set_times() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("a");
    fs::write(&path, b"x").unwrap();
    let file = File::options().write(true).open(&path).unwrap();
    for time in [START + Duration::new(1_234_567_890, 123_456_789), START - Duration::from_nanos(1), START] {
        file.set_modified(time).unwrap();
        let m = file.metadata().unwrap();
        assert_eq!(m.modified().unwrap(), time);
        let ns = match time.duration_since(START) {
            Ok(d) => d.as_nanos() as i128,
            Err(e) => -(e.duration().as_nanos() as i128),
        };
        assert_eq!(modified_ns(&m), ns);
        assert!((0..1_000_000_000).contains(&m.mtime_nsec()));
    }
    file.sync_all().unwrap();
}

#[test]
fn permissions() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("a");
    fs::write(&path, b"x").unwrap();
    fs::set_permissions(&path, Permissions::from_mode(0o750)).unwrap();
    assert_eq!(fs::metadata(&path).unwrap().permissions().mode() & 0o7777, 0o750);
    let file = File::open(&path).unwrap();
    file.set_permissions(Permissions::from_mode(0o444)).unwrap();
    let mut now = file.metadata().unwrap().permissions();
    assert!(now.readonly() && now.mode() & 0o7777 == 0o444);
    now.set_mode(0o600);
    assert!(!now.readonly());
    fs::set_permissions(&path, now).unwrap();
    assert_eq!(file.metadata().unwrap().mode() & 0o7777, 0o600);
    let gone = dir.path().join("gone");
    let error = fs::set_permissions(&gone, Permissions::from_mode(0o600)).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::NotFound);
}

fn text(path: &Path) -> String {
    fs::read_to_string(path).unwrap()
}

#[test]
fn options() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("a");
    let missing = OpenOptions::new().read(true).write(true).open(&path);
    assert_eq!(missing.unwrap_err().kind(), ErrorKind::NotFound);
    let mut made = File::options().read(true).write(true).create_new(true).mode(0o640).open(&path).unwrap();
    assert_eq!(made.metadata().unwrap().mode() & 0o777 & !0o640, 0);
    made.write_all(b"0123456789").unwrap();
    let again = OpenOptions::new().write(true).create_new(true).open(&path).unwrap_err();
    assert_eq!(again.kind(), ErrorKind::AlreadyExists);
    made.seek(SeekFrom::Start(4)).unwrap();
    let mut rest = Vec::new();
    made.read_to_end(&mut rest).unwrap();
    assert_eq!(rest, b"456789");
    let mut options = OpenOptions::new();
    options.append(true);
    if rest.len() == 6 {
        options.create(true);
    }
    options.open(&path).unwrap().write_all(b"!").unwrap();
    assert_eq!(text(&path), "0123456789!");
    options = OpenOptions::new();
    options.write(true).create(true).truncate(true).custom_flags(0);
    let mut file = options.open(&path).unwrap();
    file.write_all(b"new").unwrap();
    assert_eq!(text(&path), "new");
    assert!(options.create_new(true).open(&path).is_err());
}

#[test]
fn reads_that_stop_short() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("a");
    fs::write(&path, b"0123456789").unwrap();
    let file = File::open(&path).unwrap();
    let mut buffer = [b'-'; 4];
    assert_eq!(file.read_at(&mut buffer, 8).unwrap(), 2);
    assert_eq!(&buffer, b"89--");
    let mut done = 0;
    let mut all = [0; 10];
    while done < all.len() {
        let n = file.read_at(&mut all[done..], done as u64).unwrap();
        assert!(n > 0);
        done += n;
    }
    assert_eq!(&all, b"0123456789");
    assert_eq!(file.read_at(&mut buffer, 10).unwrap(), 0);
}

#[test]
fn absolute_paths() {
    let shown = |p: &str| std::path::absolute(p).unwrap();
    let here = std::env::current_dir().unwrap();
    for (p, end) in [("a", "a"), ("./a", "a"), ("../b/./c/", "../b/c/"), ("a/.", "a")] {
        let expected = format!("{}/{end}", here.to_str().unwrap());
        assert_eq!(shown(p).to_str(), Some(&expected[..]));
    }
    for (p, whole) in [
        ("/x/./y/..//z", "/x/y/../z"),
        ("//a/b", "//a/b"),
        ("///a//b/", "/a/b/"),
        ("/", "/"),
        ("//", "//"),
        ("//.", "//"),
        ("/.", "/"),
    ] {
        assert_eq!(shown(p).to_str(), Some(whole));
    }
    assert_eq!(shown("."), here);
    let error = std::path::absolute(PathBuf::new()).unwrap_err();
    assert_eq!((error.kind(), error.to_string()), (ErrorKind::InvalidInput, "cannot make an empty path absolute".into()));
}

#[test]
fn commands_as_text() {
    let mut c = Command::new("a b");
    c.arg("x\"").arg("é\n").env("Z", "1 2").env_remove("B").env("A", "q").current_dir("/t m");
    assert_eq!(format!("{c:?}"), "cd \"/t m\" && env -u B A=\"q\" Z=\"1 2\" \"a b\" \"x\\\"\" \"é\\n\"");
    assert_eq!(c.get_program(), "a b");
    let mut c = Command::new("p");
    c.env("Q", "1").env_clear().env("Z", "1").env_remove("B");
    assert_eq!(format!("{c:?}"), "env -i Z=\"1\" \"p\"");
    let mut c = Command::new("p");
    c.env_remove("B").env_remove("A").env("C", "1");
    assert_eq!(format!("{c:?}"), "env -u A -u B C=\"1\" \"p\"");
}

#[test]
fn processors() {
    let n = std::thread::available_parallelism().map_or(1, std::num::NonZeroUsize::get);
    assert!(n >= 1);
    let m = std::thread::available_parallelism().map_or(1, usize::from);
    assert_eq!(n, m);
}

#[test]
fn both_times() {
    let dir = tempfile::tempdir().unwrap();
    let file = File::create(dir.path().join("a")).unwrap();
    let time = START + Duration::from_secs(1000);
    let times = fs::FileTimes::new().set_accessed(time).set_modified(time + Duration::from_nanos(5));
    file.set_times(times).unwrap();
    let now = file.metadata().unwrap();
    assert_eq!((now.mtime(), now.mtime_nsec()), (1000, 5));
}

#[test]
fn a_file_without_a_name() {
    let mut file = tempfile::tempfile().unwrap();
    file.write_all(b"0123456789").unwrap();
    assert_eq!(file.metadata().unwrap().nlink(), 0);
    file.seek(SeekFrom::Start(3)).unwrap();
    let mut buffer = [0; 4];
    assert_eq!(file.read(&mut buffer).unwrap(), 4);
    assert_eq!(&buffer, b"3456");
    assert_eq!(file.read(&mut buffer).unwrap(), 3);
    assert_eq!(&buffer, b"7896");
    assert_eq!(file.read(&mut buffer).unwrap(), 0);
    assert_eq!(file.read(&mut buffer[..0]).unwrap(), 0);
}

fn long_enough(file: File, least: u64) -> Option<File> {
    let long = file.metadata().is_ok_and(|m| m.len() >= least);
    long.then_some(file)
}

#[test]
fn a_file_or_none() {
    let mut file = tempfile::tempfile().unwrap();
    file.write_all(b"0123").unwrap();
    let file = long_enough(file, 4).unwrap();
    assert!(long_enough(file, 5).is_none());
    let began = Instant::now();
    std::thread::sleep(Duration::from_millis(3));
    assert!(began.elapsed() >= Duration::from_millis(3));
    assert_eq!(format!("{:?}", std::env::var("NO_SUCH_VARIABLE_HERE")), "Err(NotPresent)");
}
