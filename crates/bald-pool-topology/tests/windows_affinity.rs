//! Windows: the CPU count follows the process affinity mask.
#![cfg(windows)]

#[test]
fn current_snapshot_counts_the_process_affinity_mask() {
    use windows_sys::Win32::System::Threading::{
        GetActiveProcessorGroupCount, GetCurrentProcess, GetProcessAffinityMask, SetProcessAffinityMask,
    };
    let (mut process, mut system) = (0usize, 0usize);
    // SAFETY: takes no arguments; the pseudo-handle names this process
    // and both outputs are writable.
    if unsafe { GetActiveProcessorGroupCount() } != 1
        || unsafe { GetProcessAffinityMask(GetCurrentProcess(), &mut process, &mut system) } == 0
        || process.count_ones() < 2
    {
        return;
    }
    // The lowest two allowed CPUs, then the whole mask again.
    let first = process.isolate_lowest_one();
    let rest = process & !first;
    let narrow = first | rest.isolate_lowest_one();
    // SAFETY: `narrow` is a subset of this process's own mask.
    assert_ne!(unsafe { SetProcessAffinityMask(GetCurrentProcess(), narrow) }, 0);
    let narrowed =
        (bald_pool_topology::TopologySnapshot::current().logical_cpus(), bald_pool_topology::usable_cpus().get());
    // SAFETY: restores this process's own mask.
    assert_ne!(unsafe { SetProcessAffinityMask(GetCurrentProcess(), process) }, 0);
    assert_eq!(narrowed, (2, 2));
    assert_eq!(bald_pool_topology::usable_cpus().get(), process.count_ones() as usize);
}
