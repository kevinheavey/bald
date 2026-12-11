//! Walks of one large library's definitions, started on every worker at once,
//! all finish. The first walk of an exact library fills every record in
//! parallel; under a `OnceLock`, a worker waiting for its share was handed
//! another walk of the same library, which waited on the lock that worker
//! held, and the link hung at 0% CPU (linking against libstdc++).
use bald_dynamic::SharedObject;
use bald_input_storage::LinkStorage;
use std::path::PathBuf;
use std::time::Duration;

/// Host libraries whose walks fill in parallel: exact (`key_slice`), with
/// more than the 4096 keys below which a walk fills serially.
fn large_exact_libraries() -> Vec<PathBuf> {
    let mut found: Vec<(usize, PathBuf)> = Vec::new();
    for directory in ["/lib/x86_64-linux-gnu", "/usr/lib/x86_64-linux-gnu", "/usr/lib/aarch64-linux-gnu", "/lib64"] {
        let Ok(entries) = std::fs::read_dir(directory) else { continue };
        for path in entries.flatten().map(|entry| entry.path()) {
            let name = path.file_name().and_then(|name| name.to_str()).unwrap_or_default();
            if !name.contains(".so") || !path.is_file() {
                continue;
            }
            let storage = LinkStorage::new();
            let Ok(data) = std::fs::read(&path) else { continue };
            let data: &[u8] = storage.retain(data);
            let Ok(dso) = bald_test_support_par::par(|par| {
                SharedObject::parse_with_policy(par, &storage, name.into(), b"", data, false, true)
            }) else {
                continue;
            };
            if let Some(keys) = dso.defs.key_slice().map(<[_]>::len).filter(|&keys| keys > 8192) {
                found.push((keys, path));
            }
        }
    }
    // The smallest such library: a walk of it is quick, and its fill
    // still splits across workers.
    found.sort();
    found.into_iter().take(1).map(|(_, path)| path).collect()
}

#[test]
fn concurrent_walks_of_one_library_finish() {
    let libraries = large_exact_libraries();
    if libraries.is_empty() {
        eprintln!("skipping: no exact host library with more than 8192 definitions");
        return;
    }
    let (done, finished) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        for threads in [8, 16] {
            let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
            for path in &libraries {
                for _ in 0..100 {
                    let storage = LinkStorage::new();
                    let data: &[u8] = storage.retain(std::fs::read(path).unwrap());
                    let name = path.display().to_string();
                    let dso = bald_test_support_par::par(|par| {
                        SharedObject::parse_with_policy(par, &storage, name, b"", data, false, true)
                    })
                    .unwrap();
                    let walk = |par: &bald_par::Par| dso.defs.iter(par).count();
                    // One walk fills on every worker while more walks of the
                    // same library keep arriving in the pool's queue: a
                    // worker waiting for its share of the fill takes one.
                    let walked = std::sync::atomic::AtomicUsize::new(0);
                    std::thread::scope(|scope| {
                        scope.spawn(|| {
                            bald_test_support_par::install(&pool, |par| {
                                par.in_place_scope(|_, inner| {
                                    for _ in 0..48 {
                                        inner.spawn(|par, _| {
                                            _ = walked.fetch_add(walk(par), std::sync::atomic::Ordering::Relaxed)
                                        });
                                    }
                                })
                            });
                        });
                        let count = bald_test_support_par::install(&pool, walk);
                        assert!(count > 8192, "{}: {count}", path.display());
                    });
                    assert!(walked.into_inner() > 0);
                }
            }
        }
        done.send(()).unwrap();
    });
    // The walks take about a second; a hang never sends. Before the fix
    // every run on a 32-thread host hung.
    finished.recv_timeout(Duration::from_secs(60)).expect("concurrent walks of one library hung");
}
