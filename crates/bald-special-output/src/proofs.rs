use super::{Redirect, Sink, TemporaryOutput};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU8, Ordering::Relaxed};

// One name, initially the temporary output or the ordinary output.
// An independent creator can claim it between cleanup and rollback.
static PRESENT: AtomicBool = AtomicBool::new(true);
static FAIL_FIRST: AtomicBool = AtomicBool::new(false);
static UNLINKS: AtomicU8 = AtomicU8::new(0);

#[expect(dead_code, reason = "Kani stub")]
fn unlink<P: AsRef<Path>>(path: P) -> std::io::Result<()> {
    assert!(path.as_ref().as_os_str().as_encoded_bytes() == b"t");
    // Only the first attempt can fail. A retry would remove whatever
    // file now owns the path, so count attempts even on error.
    if UNLINKS.fetch_add(1, Relaxed) == 0 && FAIL_FIRST.load(Relaxed) {
        return Err(std::io::ErrorKind::PermissionDenied.into());
    }
    if PRESENT.swap(false, Relaxed) { Ok(()) } else { Err(std::io::ErrorKind::NotFound.into()) }
}

#[kani::proof]
#[kani::unwind(4)]
#[kani::stub(std::fs::remove_file, unlink)]
fn redirected_failure_does_not_unlink_a_new_owner() {
    let output = Path::new("t");
    let fail: bool = kani::any();
    FAIL_FIRST.store(fail, Relaxed);
    let redirected: bool = kani::any();
    let ld_lld: bool = kani::any();
    let protected: bool = kani::any();
    let tracked: bool = kani::any();
    let redirect = redirected.then(|| Redirect {
        target: PathBuf::from("s"),
        temporary: TemporaryOutput(output.to_owned()),
        sink: match kani::any::<u8>() {
            0 => Sink::Null,
            1 => Sink::Stdout,
            _ => Sink::Target,
        },
    });

    let failed = super::abandon(redirect, ld_lld, || !protected && tracked);
    assert!(UNLINKS.load(Relaxed) == u8::from(redirected));
    assert!(PRESENT.load(Relaxed) == (!redirected || fail));

    let reused = redirected && kani::any();
    if reused {
        PRESENT.store(true, Relaxed);
    }
    failed.after_rollback(output);
    let remove = ld_lld && tracked && !protected;
    if redirected {
        if fail {
            assert!(PRESENT.load(Relaxed));
        } else {
            assert!(PRESENT.load(Relaxed) == reused);
        }
        assert!(UNLINKS.load(Relaxed) == 1);
    } else {
        assert!(PRESENT.load(Relaxed) == (!remove || fail));
        assert!(UNLINKS.load(Relaxed) == u8::from(remove));
    }
    kani::cover!(!fail && reused && remove, "LLD would remove the new owner's file");
    kani::cover!(!fail && redirected && !reused && remove, "no second unlink of a missing temporary");
    kani::cover!(!fail && !redirected && remove, "remove a tracked ordinary output");
    kani::cover!(fail && reused && remove, "no retry after failed unlink and name reuse");
    kani::cover!(fail && !redirected && remove, "ordinary cleanup fails once");
    kani::cover!(!redirected && ld_lld && protected && tracked, "preserve an input");
}
