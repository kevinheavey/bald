//! A relink cache's note of a file survives a new name, where the filesystem
//! keeps a write generation (APFS), and no write leaves it as it was. Windows
//! notes a file by its last-write and creation times alone, which a new name
//! keeps and a write that puts the last-write time back does not move.

use bald_input_generation_note::{path_note, path_note_racy};

fn scratch(name: &str) -> std::path::PathBuf {
    let directory = std::env::temp_dir().join(format!("bald-generation-notes-{}-{name}", std::process::id()));
    let _ = std::fs::remove_dir_all(&directory);
    std::fs::create_dir_all(&directory).unwrap();
    directory
}

fn note(path: &std::path::Path) -> bald_input_name::NoteTime {
    path_note(path, &std::fs::metadata(path).unwrap())
}

#[cfg(unix)]
#[test]
fn writes_always_change_the_note() {
    use bald_input_generation_note::file_note;
    use std::io::{Seek as _, Write as _};
    let directory = scratch("writes");
    let path = directory.join("input.o");
    std::fs::write(&path, b"0123456789abcdef").unwrap();
    let mut seen = vec![note(&path)];
    let mtime = std::fs::metadata(&path).unwrap().modified().unwrap();
    // The same size, with the mtime put back, as `cp -p` or `touch -r` leave it.
    let mut file = std::fs::OpenOptions::new().write(true).open(&path).unwrap();
    file.write_all(b"X").unwrap();
    file.set_modified(mtime).unwrap();
    seen.push(note(&path));
    file.seek(std::io::SeekFrom::Start(8)).unwrap();
    file.write_all(b"Y").unwrap();
    file.set_modified(mtime).unwrap();
    seen.push(note(&path));
    file.set_len(4).unwrap();
    file.set_len(16).unwrap();
    file.set_modified(mtime).unwrap();
    seen.push(note(&path));
    for (index, earlier) in seen.iter().enumerate() {
        assert!(seen[index + 1..].iter().all(|later| later != earlier), "write {index} left the note as it was");
    }
    let opened = std::fs::File::open(&path).unwrap();
    assert_eq!(file_note(&opened, &opened.metadata().unwrap()), note(&path));
    let _ = std::fs::remove_dir_all(&directory);
}

/// On APFS a hard link or a rename keeps the note, and a fresh note is never
/// racy; on Windows they keep it too; elsewhere the ctime they move changes it.
#[test]
fn a_new_name_keeps_the_note_where_there_is_a_write_generation() {
    let directory = scratch("names");
    let path = directory.join("input.o");
    std::fs::write(&path, b"0123456789abcdef").unwrap();
    let before = note(&path);
    let linked = directory.join("linked.o");
    std::fs::hard_link(&path, &linked).unwrap();
    let renamed = directory.join("renamed.o");
    std::fs::rename(&path, &renamed).unwrap();
    let generation = cfg!(target_os = "macos") && apfs(&directory);
    let kept = generation || cfg!(windows);
    assert_eq!(note(&linked) == before, kept);
    assert_eq!(note(&renamed) == before, kept);
    let (_, racy) = path_note_racy(&linked, &std::fs::metadata(&linked).unwrap());
    assert!(!generation || !racy, "a generation note is never racy");
    let _ = std::fs::remove_dir_all(&directory);
}

/// Whether `directory` is on APFS, which keeps write generations.
#[cfg(target_os = "macos")]
fn apfs(directory: &std::path::Path) -> bool {
    use std::os::unix::ffi::OsStrExt as _;
    let path = std::ffi::CString::new(directory.as_os_str().as_bytes()).unwrap();
    // SAFETY: a NUL-terminated path and a zeroed statfs the call fills.
    let mut info: libc::statfs = unsafe { std::mem::zeroed() };
    // SAFETY: as above.
    if unsafe { libc::statfs(path.as_ptr(), &raw mut info) } != 0 {
        return false;
    }
    // SAFETY: statfs NUL-terminates the type name.
    unsafe { std::ffi::CStr::from_ptr(info.f_fstypename.as_ptr()) }.to_bytes() == b"apfs"
}

#[cfg(not(target_os = "macos"))]
fn apfs(_directory: &std::path::Path) -> bool {
    false
}
