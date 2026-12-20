//! Use a separate process so no other test has initialized the CPU budget.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use bald_pool_topology::{CpuMask, TopologySnapshot, inherited_cpus, usable_cpus};

fn allowed() -> Option<Vec<usize>> {
    let mask = CpuMask::current()?;
    Some((0..nix::sched::CpuSet::count()).filter(|&cpu| mask.contains(cpu)).collect())
}

#[test]
fn helper_placement_preserves_the_linkers_affinity_and_budget() {
    let Some(before) = allowed() else { return };
    let Ok(budget) = std::thread::available_parallelism() else { return };
    let helper = std::thread::spawn(|| {
        TopologySnapshot::prefer_performance_core_for_helper();
        allowed()
    })
    .join()
    .unwrap()
    .unwrap();
    assert!(!helper.is_empty());
    assert!(helper.iter().all(|cpu| before.contains(cpu)));
    assert_eq!(allowed().as_ref(), Some(&before));
    assert_eq!(inherited_cpus(), None);
    assert_eq!(usable_cpus(), budget);
}
