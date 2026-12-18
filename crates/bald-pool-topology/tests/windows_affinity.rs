//! Windows: the CPU count follows the process affinity mask.
#![cfg(windows)]

#[test]
fn current_snapshot_counts_the_process_affinity_mask() {
    let Some(process) = bald_execution::process_affinity() else { return };
    if process.count_ones() < 2 {
        return;
    }
    // The lowest two allowed CPUs, then the whole mask again.
    let first = process.isolate_lowest_one();
    let rest = process & !first;
    let narrow = first | rest.isolate_lowest_one();
    assert!(bald_execution::set_process_affinity(narrow));
    let narrowed =
        (bald_pool_topology::TopologySnapshot::current().logical_cpus(), bald_pool_topology::usable_cpus().get());
    assert!(bald_execution::set_process_affinity(process));
    assert_eq!(narrowed, (2, 2));
    assert_eq!(bald_pool_topology::usable_cpus().get(), process.count_ones() as usize);
}
