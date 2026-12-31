#[link(name = "host")]
unsafe extern "C" {
    fn scheduler_run(workers: usize, count: usize, trace: bool, job: extern "C" fn(usize) -> u64) -> u64;
}

pub fn schedule(workers: usize, count: usize, trace: bool, job: extern "C" fn(usize) -> u64) -> u64 {
    // SAFETY: the callback accepts every index, needs no borrowed state,
    // and cannot unwind. Every worker is joined before this call returns.
    unsafe { scheduler_run(workers, count, trace, job) }
}
