// Keep these tests deterministic. No timing assumptions about when workers run.
use crossbeam_utils::thread::scope;
use std::sync::atomic::{AtomicUsize, Ordering};

struct Count<'a>(&'a AtomicUsize);
impl Drop for Count<'_> {
    fn drop(&mut self) {
        self.0.fetch_add(1, Ordering::SeqCst);
    }
}

fn main() {
    #[cfg(feature = "bound")]
    {
        fn require<T: std::os::unix::thread::JoinHandleExt>() {}
        require::<crossbeam_utils::thread::ScopedJoinHandle<'static, ()>>();
    }
    let drops = AtomicUsize::new(0);
    let mut borrowed = 0;
    scope(|s| {
        let child = s.spawn(|_| {
            borrowed += 1;
            Count(&drops)
        });
        let value = child.join().unwrap();
        assert_eq!(drops.load(Ordering::SeqCst), 0);
        drop(value);
        assert_eq!(drops.load(Ordering::SeqCst), 1);
        let failed = s.spawn(|_| {
            let _guard = Count(&drops);
            panic!("joined");
        });
        let error = failed.join().unwrap_err();
        assert_eq!(error.downcast_ref::<&str>(), Some(&"joined"));
        assert_eq!(drops.load(Ordering::SeqCst), 2);
    })
    .unwrap();
    assert_eq!(borrowed, 1);

    let failed = scope(|s| {
        drop(s.spawn(|_| {
            let _guard = Count(&drops);
            borrowed += 1;
            panic!("unjoined");
        }));
    });
    assert!(failed.is_err());
    assert_eq!(borrowed, 2);
    assert_eq!(drops.load(Ordering::SeqCst), 3);

    #[cfg(feature = "native")]
    native_handles();
}

#[cfg(feature = "native")]
fn native_handles() {
    use std::os::unix::thread::JoinHandleExt;
    use std::sync::mpsc::channel;
    for consume in [false, true] {
        let drops = AtomicUsize::new(0);
        let reference = &drops;
        let result = scope(|s| {
            let (id_tx, id_rx) = channel();
            let (release, ready) = channel();
            let child = s.spawn(move |_| {
                let _guard = Count(reference);
                // SAFETY: pthread_self takes no arguments and identifies this live thread.
                id_tx.send(unsafe { libc::pthread_self() }).unwrap();
                ready.recv().unwrap();
                if consume {
                    panic!("scope must still join");
                }
                42
            });
            let actual = id_rx.recv().unwrap();
            let borrowed = child.as_pthread_t();
            if consume {
                let owned = child.into_pthread_t();
                release.send(()).unwrap();
                assert_eq!(owned, actual);
            } else {
                release.send(()).unwrap();
                assert_eq!(child.join().unwrap(), 42);
            }
            assert_eq!(borrowed, actual);
        });
        assert_eq!(result.is_err(), consume);
        assert_eq!(drops.load(Ordering::SeqCst), 1);
    }
}
