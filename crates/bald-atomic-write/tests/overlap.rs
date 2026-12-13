//! Force both writers to have incomplete files at the same time. Observe
//! the destination between commits and read already-open handles afterwards.
use bald_atomic_write::{replace_with, replace_with_exchange};
use std::fs::{self, File};
use std::io::{self, Read, Write};
use std::path::Path;
use std::sync::mpsc::{Sender, channel};
use std::thread::{Scope, ScopedJoinHandle};
use std::time::Duration;

const OLD: &[u8] = &[0x11; 4097];
const FIRST: &[u8] = &[0x22; 8193];
const SECOND: &[u8] = &[0x33; 12291];
const LIMIT: Duration = Duration::from_secs(10);

fn stage<'a>(
    scope: &'a Scope<'a, '_>,
    path: &'a Path,
    exchange: bool,
    image: &'a [u8],
    fail: bool,
) -> (Sender<()>, ScopedJoinHandle<'a, io::Result<()>>) {
    let (ready, partial) = channel();
    let (resume, proceed) = channel();
    let writer = scope.spawn(move || {
        let write = |file: &mut File| {
            file.write_all(&image[..4095])?;
            ready.send(()).unwrap();
            proceed.recv_timeout(LIMIT).unwrap();
            file.write_all(&image[4095..])?;
            if fail { Err(io::Error::other("rejected image")) } else { Ok(()) }
        };
        if exchange { replace_with_exchange(path, write) } else { replace_with(path, write) }
    });
    partial.recv_timeout(LIMIT).unwrap();
    (resume, writer)
}

fn retained(mut handle: File, expected: &[u8]) {
    let mut bytes = Vec::new();
    handle.read_to_end(&mut bytes).unwrap();
    assert_eq!(bytes, expected);
}

#[test]
fn overlapping_writers_only_publish_finished_images() {
    for first_exchange in [false, true] {
        for second_exchange in [false, true] {
            for fail in [false, true] {
                let dir = tempfile::tempdir().unwrap();
                let path = dir.path().join("snapshot");
                fs::write(&path, OLD).unwrap();
                std::thread::scope(|scope| {
                    let (release_first, first) = stage(scope, &path, first_exchange, FIRST, false);
                    let (release_second, second) = stage(scope, &path, second_exchange, SECOND, fail);
                    let previous = File::open(&path).unwrap();
                    assert_eq!(fs::read(&path).unwrap(), OLD);
                    release_first.send(()).unwrap();
                    first.join().unwrap().unwrap();
                    let intermediate = File::open(&path).unwrap();
                    assert_eq!(fs::read(&path).unwrap(), FIRST);
                    release_second.send(()).unwrap();
                    let result = second.join().unwrap();
                    if fail {
                        assert_eq!(result.unwrap_err().to_string(), "rejected image");
                    } else {
                        result.unwrap();
                    }
                    assert_eq!(fs::read(&path).unwrap(), if fail { FIRST } else { SECOND });
                    retained(previous, OLD);
                    retained(intermediate, FIRST);
                });
                assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 1);
            }
        }
    }
}
