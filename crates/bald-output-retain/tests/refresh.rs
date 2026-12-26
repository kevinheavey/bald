#![cfg(target_os = "linux")]

use bald_output_retain::{path_beside, restore, retain, retain_through_links};
use std::fs::{self, File};
use std::io::Read as _;
use std::os::unix::fs::{FileExt as _, MetadataExt as _, PermissionsExt as _};
use std::path::Path;
use std::time::{Duration, SystemTime};

const LEN: usize = (8 << 20) + 77;

fn write(path: &Path, bytes: &[u8], time: u64) {
    fs::write(path, bytes).unwrap();
    let file = File::options().write(true).open(path).unwrap();
    file.set_modified(SystemTime::UNIX_EPOCH + Duration::from_secs(time)).unwrap();
}

#[test]
fn a_retained_copy_tracks_distant_edits_and_restores_the_last_program() {
    let dir = tempfile::tempdir().unwrap();
    let (output, cache) = (dir.path().join("a"), dir.path().join("cache"));
    let kept = path_beside(&cache);
    let mut bytes = vec![3; LEN];
    write(&output, &bytes, 10);
    bald_test_support_par::par(|par| {
        retain(par, &output, &cache);
        for time in 11..14 {
            for at in [0, (16 << 10) - 1, 16 << 10, (4 << 20) + 15, LEN - 1] {
                bytes[at] ^= 0x80;
            }
            write(&output, &bytes, time);
            fs::set_permissions(&output, fs::Permissions::from_mode(0o751)).unwrap();
            retain_through_links(par, &output, &cache);
            let (source, copy) = (fs::metadata(&output).unwrap(), fs::metadata(&kept).unwrap());
            assert_ne!(source.ino(), copy.ino());
            assert_eq!(source.modified().unwrap(), copy.modified().unwrap());
            assert_eq!(copy.mode() & 0o777, 0o751);
            assert_eq!(fs::read(&kept).unwrap(), bytes);
        }
        let expected = bald_input_name::metadata_identity(&fs::metadata(&output).unwrap());
        fs::remove_file(&output).unwrap();
        assert!(restore(par, &output, &cache, expected));
        assert_eq!(fs::read(&output).unwrap(), bytes);
    });
}

#[test]
fn a_held_or_shared_previous_copy_is_never_written_through() {
    let dir = tempfile::tempdir().unwrap();
    let (output, cache) = (dir.path().join("a"), dir.path().join("cache"));
    let (kept, other) = (path_beside(&cache), dir.path().join("other"));
    let mut bytes = vec![17; LEN];
    write(&output, &bytes, 10);
    bald_test_support_par::par(|par| {
        retain(par, &output, &cache);
        let mut reader = File::open(&kept).unwrap();
        bytes[LEN - 1] = 33;
        write(&output, &bytes, 11);
        retain(par, &output, &cache);
        let mut previous = Vec::new();
        reader.read_to_end(&mut previous).unwrap();
        assert_eq!(previous, vec![17; LEN]);
        assert_eq!(fs::read(&kept).unwrap(), bytes);

        fs::hard_link(&kept, &other).unwrap();
        let source = File::options().write(true).open(&output).unwrap();
        source.write_all_at(&[44], 0).unwrap();
        retain(par, &output, &cache);
        assert_eq!(fs::read(other).unwrap(), bytes);
        bytes[0] = 44;
        assert_eq!(fs::read(kept).unwrap(), bytes);
    });
}
