// Transport preserves each numeric handle. An explicit startup list gives
// the worker no original caller handles, even if it reuses their numbers.
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed};
include!("worker_handles.rs");

static OUT: AtomicUsize = AtomicUsize::new(0);
static ERR: AtomicUsize = AtomicUsize::new(0);
static COUNT: AtomicUsize = AtomicUsize::new(0);
static WITNESS: AtomicUsize = AtomicUsize::new(0);
static CLOSED: AtomicBool = AtomicBool::new(false);

fn caller_handles() -> Vec<InheritedCallerHandle> {
    let mut handles = Vec::with_capacity(2);
    if COUNT.load(Relaxed) > 0 {
        handles.push(InheritedCallerHandle(OUT.load(Relaxed)));
    }
    if COUNT.load(Relaxed) == 2 {
        handles.push(InheritedCallerHandle(ERR.load(Relaxed)));
    }
    handles
}

type HANDLE = usize;
#[expect(non_snake_case, reason = "Win32 stub")]
unsafe fn CloseHandle(handle: HANDLE) {
    if handle == WITNESS.load(Relaxed) {
        assert!(!CLOSED.swap(true, Relaxed));
    }
}

struct Child {
    listed: bool,
    pipe: NotifyPipe,
    values: [Option<usize>; 2],
}
fn transport(listed: bool, pipe: NotifyPipe, callers: &[InheritedCallerHandle]) -> Option<Child> {
    assert!(callers.len() <= 2);
    Some(Child { listed, pipe, values: [callers.first().map(|h| h.0), callers.get(1).map(|h| h.0)] })
}

fn spawn_worker(_: &Path, pipe: NotifyPipe, callers: &[InheritedCallerHandle]) -> Option<Child> {
    transport(true, pipe, callers)
}
fn spawn_inheriting(_: &Path, pipe: NotifyPipe, callers: &[InheritedCallerHandle]) -> Option<Child> {
    transport(false, pipe, callers)
}

#[kani::proof]
#[kani::unwind(4)]
fn a_listed_worker_never_closes_an_unrelated_handle() {
    let (out, err, witness, pipe): (usize, usize, usize, usize) = kani::any();
    // Filtering and deduplication yield zero, one or two distinct handles.
    let count: usize = kani::any();
    kani::assume(count <= 2);
    COUNT.store(count, Relaxed);
    kani::assume(out != 0 && err != 0 && out != err);
    OUT.store(out, Relaxed);
    ERR.store(err, Relaxed);
    WITNESS.store(witness, Relaxed);
    let listed: bool = kani::any();
    let pipe = NotifyPipe(pipe);
    let launch = if listed { WorkerLaunch::ExplicitHandles(pipe) } else { WorkerLaunch::InheritAll(pipe) };
    let child = launch.spawn(Path::new("worker")).unwrap();
    assert!(child.listed == listed && child.pipe.0 == pipe.0);
    let ours: [usize; 2] = kani::any();
    for value in child.values.into_iter().flatten() {
        InheritedCallerHandle(value).close(child.pipe, &ours);
    }
    let first = !listed && count >= 1;
    let second = !listed && count == 2;
    let inherited = (first && out == witness) || (second && err == witness);
    let protected = witness == pipe.0 || witness == ours[0] || witness == ours[1];
    assert!(CLOSED.load(Relaxed) == (inherited && !protected));
    assert!(child.values == [first.then_some(out), second.then_some(err)]);
    kani::cover!(!listed && count == 0, "no caller handles inherited");
    kani::cover!(count == 1 && inherited && !protected, "one deduplicated caller handle closed");
    kani::cover!(listed && count > 0 && witness == out && !protected, "listed worker reused a caller's handle value");
    kani::cover!(inherited && witness == err && !protected, "fallback closes inherited stderr");
    kani::cover!(inherited && witness == ours[0], "worker's standard handle survives");
    kani::cover!(inherited && witness == pipe.0, "notification pipe survives");
}
