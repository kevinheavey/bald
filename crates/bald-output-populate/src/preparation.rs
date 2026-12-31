pub enum Preparation {
    Mapped(std::fs::File, memmap2::MmapMut),
    Worker(crate::Preparing),
}

impl Preparation {
    /// A mapping held for comparisons has no worker, and a finished worker
    /// can no longer act on a change to the preparation limit.
    pub fn is_running(&self) -> bool {
        matches!(self, Self::Worker(worker) if !worker.is_finished())
    }

    pub fn join(self) -> std::thread::Result<(std::fs::File, memmap2::MmapMut)> {
        match self {
            Self::Mapped(file, map) => Ok((file, map)),
            Self::Worker(handle) => handle.join(),
        }
    }
}
