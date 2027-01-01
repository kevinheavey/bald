//! All fresh output faults contend on the same file's page-cache lock.
//! On a machine with many L3 caches, keep the lock on one of them.

use bald_failure::Failure;
use nix::sched::{CpuSet, sched_getaffinity, sched_getcpu, sched_setaffinity};
use nix::unistd::Pid;

/// The dedicated preparation thread calls this just before spawning its
/// workers. They inherit its mask. No foreground or pool thread moves.
pub(super) fn workers(requested: usize) -> usize {
    if place(requested).is_ok() { requested } else { requested.min(4) }
}

fn place(workers: usize) -> Result<(), Failure> {
    let own = Pid::from_raw(0);
    let allowed = sched_getaffinity(own).map_err(|_| Failure::Io)?;
    // Follow the scheduler's choice of cache. Concurrent links need not
    // all pile onto the first one.
    let here = sched_getcpu().map_err(|_| Failure::Io)?;
    let group = domain(
        &allowed,
        here,
        workers,
        || Some(bald_cache_domain::l3(here)?.0),
        |cpu| {
            let list = bald_cache_domain::cpu_file(cpu, "topology/thread_siblings_list")?;
            let siblings = bald_cache_domain::cpu_list(&list)?;
            siblings.contains(&cpu).then(|| siblings[0])
        },
    )
    .ok_or(Failure::Unproven)?;
    sched_setaffinity(own, &group).map_err(|_| Failure::Io)
}

fn domain(
    allowed: &CpuSet,
    here: usize,
    workers: usize,
    shared: impl FnOnce() -> Option<Vec<usize>>,
    mut core: impl FnMut(usize) -> Option<usize>,
) -> Option<CpuSet> {
    let count = (0..CpuSet::count()).filter(|&cpu| allowed.is_set(cpu) == Ok(true)).count();
    if count < 24 {
        return None;
    }
    let mut group = CpuSet::new();
    let mut available = 0;
    let mut cores = Vec::new();
    for cpu in shared()? {
        if allowed.is_set(cpu).ok()? {
            group.set(cpu).ok()?;
            available += 1;
            if cores.len() < workers {
                let id = core(cpu)?;
                if !cores.contains(&id) {
                    cores.push(id);
                }
            }
        }
    }
    // Leave compact and dual-domain placements alone. SMT siblings
    // share execution resources and do not justify adding workers.
    (group.is_set(here).ok()? && cores.len() >= workers && 2 * available < count).then_some(group)
}

#[cfg(test)]
mod tests {
    use super::{CpuSet, domain};

    fn mask(cpus: impl Iterator<Item = usize>) -> CpuSet {
        let mut allowed = CpuSet::new();
        for cpu in cpus {
            allowed.set(cpu).unwrap();
        }
        allowed
    }

    #[test]
    fn restrict_to_available_cpus_in_the_current_cache() {
        let allowed = mask(2..50);
        let shared = || Some((0..8).chain(48..56).collect());
        let chosen = domain(&allowed, 3, 6, shared, |cpu| Some(cpu % 48)).unwrap();
        assert_eq!(chosen, mask((2..8).chain(48..50)));
        assert!(domain(&allowed, 1, 6, shared, Some).is_none());
        assert!(domain(&allowed, 9, 6, shared, Some).is_none());
    }

    #[test]
    fn avoid_crowding_a_small_or_unknown_cache() {
        let allowed = mask(0..24);
        let shared = || Some((0..8).collect());
        assert!(domain(&mask(0..23), 0, 4, || unreachable!(), Some).is_none());
        assert!(domain(&allowed, 0, 6, || Some((0..12).collect()), Some).is_none());
        assert!(domain(&allowed, 0, 6, shared, |cpu| Some(cpu / 2)).is_none());
        assert!(domain(&allowed, 0, 4, shared, |cpu| Some(cpu / 2)).is_some());
        assert!(domain(&allowed, 0, 4, shared, |_| None).is_none());
        assert!(domain(&allowed, 0, 4, || None, Some).is_none());
        assert!(domain(&allowed, 0, 4, || Some(vec![CpuSet::count()]), Some).is_none());
    }
}
