//! A generation is an eight-byte payload in an executable-mode file.
//! Keep the inode separate from the payload to check true restoration.
use bald_output_io::{OutputMode, OutputTransaction, write_file, write_fresh_file};
use bald_par::Par;
use std::fs;
use std::os::unix::fs::{MetadataExt, PermissionsExt, symlink};
use std::path::Path;
use std::sync::{Arc, Mutex};

fn read(path: &Path) -> (u64, u64) {
    match fs::symlink_metadata(path) {
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => (0, 0),
        Ok(m) if m.is_symlink() => {
            assert_eq!(fs::read_link(path).unwrap(), Path::new("missing"));
            (99, m.ino())
        }
        Ok(m) => {
            assert!(m.is_file() && m.mode() & 0o111 != 0);
            let bytes = fs::read(path).unwrap();
            (u64::from_le_bytes(bytes.try_into().unwrap()), m.ino())
        }
        Err(err) => panic!("{err}"),
    }
}

fn replace(path: &Path, dangling: bool) {
    let other = path.with_file_name("other");
    if dangling {
        symlink("missing", &other).unwrap();
    } else {
        fs::write(&other, 99u64.to_le_bytes()).unwrap();
        fs::set_permissions(&other, fs::metadata(path).unwrap().permissions()).unwrap();
    }
    fs::rename(other, path).unwrap();
}

fn step(par: &Par, path: &Path, value: u64, reuse: bool, case: usize) {
    let tx = OutputTransaction::default();
    let old = read(path);
    let consume = reuse && old.0 != 0;
    let sibling = path.with_file_name("sibling");
    let block = || {
        write_fresh_file::<true>(par, &sibling, b"side", &tx).unwrap();
        fs::create_dir(&sibling).unwrap();
    };
    if case == 3 {
        block();
    }
    let bytes = value.to_le_bytes();
    if reuse {
        write_file(par, path, &bytes, &tx, OutputMode::Executable).unwrap();
    } else {
        write_fresh_file::<true>(par, path, &bytes, &tx).unwrap();
    }
    if case == 4 {
        block();
    }
    let working = tx.resolve(path).into_owned();
    assert_ne!(working, path);
    let candidate = read(&working);
    assert_eq!(candidate.0, value);
    assert_eq!(old.1 == candidate.1, consume);
    let staged = read(path);
    let log = Arc::new(Mutex::new(Vec::new()));
    for i in [1i32, 2] {
        let (record, retract) = (log.clone(), log.clone());
        tx.after_publish(move |_| record.lock().unwrap().push(i), move || retract.lock().unwrap().push(-i));
    }
    let installed;
    let mut displaced = working.clone();
    let error = match case {
        0 => {
            let done = tx.commit(par).unwrap();
            let mut paths = done.take_superseded();
            if let Some(saved) = paths.pop() {
                displaced = saved;
            }
            assert!(paths.is_empty());
            installed = read(path);
            false
        }
        1 => {
            installed = read(path);
            tx.rollback().is_err()
        }
        3 | 4 | 9 => {
            if case == 9 {
                fs::remove_file(&working).unwrap();
            }
            let failed = tx.commit(par).err().expect("expected a blocked installation");
            assert!(failed.error.to_string().contains("cannot publish output file"));
            installed = read(path);
            failed.transaction.rollback().is_err()
        }
        2 | 5..=8 | 10 => {
            tx.publish(par).unwrap();
            installed = read(path);
            if staged.0 != 0 {
                assert_eq!(read(&working), old);
            }
            match case {
                5 | 8 => replace(path, case == 8),
                6 => fs::remove_file(path).unwrap(),
                7 => replace(&working, false),
                10 => chmod(path.parent().unwrap(), 0o500),
                _ => {}
            }
            let failed = tx.rollback().is_err();
            if case == 10 {
                chmod(path.parent().unwrap(), 0o700);
            }
            failed
        }
        _ => unreachable!(),
    };
    if case == 3 || case == 4 {
        fs::remove_dir(&sibling).unwrap();
    }
    let after = read(path);
    let saved = read(&displaced);
    for (v, inode) in [staged, installed, after, saved] {
        if v == value {
            assert_eq!(inode, candidate.1);
        }
        if v == old.0 {
            assert_eq!(inode, old.1);
        }
        if v == 99 {
            assert!(inode != candidate.1 && inode != old.1);
        }
    }
    if saved.0 != 0 {
        fs::remove_file(&displaced).unwrap();
    }
    assert_eq!(fs::read_dir(path.parent().unwrap()).unwrap().count(), usize::from(after.0 != 0));
    let callbacks = match log.lock().unwrap().as_slice() {
        [] => 0,
        [1, 2] => 1,
        [1, 2, -2, -1] => 2,
        other => panic!("unexpected callback order: {other:?}"),
    };
    println!("{} {} {} {} {} {callbacks}", staged.0, installed.0, after.0, saved.0, u8::from(error));
}

fn chmod(path: &Path, mode: u32) {
    fs::set_permissions(path, fs::Permissions::from_mode(mode)).unwrap();
}

// Exercise the POSIX primitive independently. In production the saved
// entry and destination normally share a parent. Two private directories
// let us deny only the final unlink without simulating syscall results.
fn primitive(root: &Path) -> bool {
    let dir = root.join("backups");
    fs::create_dir(&dir).unwrap();
    let saved = dir.join("saved");
    let dest = root.join("target");
    fs::write(&saved, 1u64.to_le_bytes()).unwrap();
    chmod(&saved, 0o700);
    let old = read(&saved);
    fs::write(&dest, 2u64.to_le_bytes()).unwrap();
    chmod(&dest, 0o700);
    let occupied = read(&dest);
    let result = bald_output_stage::restore_absent(&saved, &dest);
    assert_eq!(result.unwrap_err().kind(), std::io::ErrorKind::AlreadyExists);
    assert_eq!(read(&dest), occupied);
    assert_eq!(read(&saved), old);
    fs::remove_file(&dest).unwrap();
    // Privileged test users can bypass the permission bits.
    chmod(&dir, 0o500);
    let blocked = match fs::File::create(dir.join("test")) {
        Err(e) if e.kind() == std::io::ErrorKind::PermissionDenied => true,
        Err(e) => panic!("{e}"),
        Ok(_) => false,
    };
    let result = bald_output_stage::restore_absent(&saved, &dest);
    chmod(&dir, 0o700);
    if blocked {
        assert_eq!(result.unwrap_err().kind(), std::io::ErrorKind::PermissionDenied);
        assert_eq!(read(&dest), old);
        assert_eq!(read(&saved), old);
        fs::remove_file(&dest).unwrap();
        bald_output_stage::restore_absent(&saved, &dest).unwrap();
    } else {
        result.unwrap();
    }
    assert_eq!(read(&dest), old);
    assert!(!saved.try_exists().unwrap());
    println!("permissions {}", u8::from(blocked));
    blocked
}

fn main() {
    let root = std::env::args_os().nth(1).unwrap();
    let blocked = primitive(Path::new(&root));
    Par::enter(move |par| {
        let run = |n: usize, cases: &[(bool, usize)]| {
            let dir = Path::new(&root).join(n.to_string());
            fs::create_dir(&dir).unwrap();
            for (i, &(reuse, case)) in cases.iter().enumerate() {
                step(par, &dir.join("image"), (i + 1) as u64, reuse, case);
            }
        };
        let mut n = 0;
        // Every ordered triple of the first five outcomes and either writer.
        for x in 0..1000 {
            let ops = [x / 100, x / 10 % 10, x % 10].map(|k| (k >= 5, k % 5));
            run(n, &ops);
            n += 1;
        }
        for old in [false, true] {
            for reuse in [false, true] {
                for case in 5..(if blocked { 11 } else { 10 }) {
                    if case == 7 && (!old || reuse) {
                        continue;
                    }
                    let mut ops = Vec::new();
                    if old {
                        ops.push((false, 0));
                    }
                    ops.push((reuse, case));
                    run(n, &ops);
                    n += 1;
                }
            }
        }
    });
}
