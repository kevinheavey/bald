#[derive(Clone, Copy)]
pub(super) struct NotifyPipe(pub(super) usize);
#[derive(PartialEq)]
struct InheritedCallerHandle(usize);

enum WorkerLaunch {
    ExplicitHandles(NotifyPipe),
    InheritAll(NotifyPipe),
}

impl WorkerLaunch {
    fn spawn(self, program: &Path) -> Option<Child> {
        match self {
            // No caller handles accompany the explicit list. Their numeric
            // values could identify unrelated files in the worker.
            Self::ExplicitHandles(pipe) => spawn_worker(program, pipe, &[]),
            Self::InheritAll(pipe) => spawn_inheriting(program, pipe, &caller_handles()),
        }
    }
}

impl InheritedCallerHandle {
    fn close(self, pipe: NotifyPipe, ours: &[usize]) {
        if self.0 != 0 && self.0 != pipe.0 && !ours.contains(&self.0) {
            // SAFETY: the parent lists only inheritable handles, once each.
            unsafe { CloseHandle(self.0 as HANDLE) };
        }
    }
}
