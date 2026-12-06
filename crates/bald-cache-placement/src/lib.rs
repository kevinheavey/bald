//! Keep a short link on the physical cores that share the last-level cache
//! of the CPU it starts on. Its working set is small, so spreading its
//! workers over other cache domains or onto SMT siblings only adds cache
//! traffic: on a 96-CPU EPYC with 6-core L3 domains, Firedancer's 497 links
//! one at a time took 5.2 s on one domain's cores, 6.4 s on 8 cores over two
//! domains and 8.3 s on all CPUs. Concurrent links start on different CPUs,
//! so they also spread over the domains.

/// The cores this link is confined to now, if it is.
pub fn confined() -> Option<usize> {
    #[cfg(target_os = "linux")]
    {
        Some(linux::CONFINED.load(std::sync::atomic::Ordering::Relaxed)).filter(|&cores| cores != 0)
    }
    #[cfg(not(target_os = "linux"))]
    {
        None
    }
}

/// Undo [`confine_to_local_cache`] for this thread (later threads inherit
/// the restored mask), when the link finds its domain crowded.
pub fn unconfine() -> bool {
    #[cfg(target_os = "linux")]
    {
        linux::unconfine()
    }
    #[cfg(not(target_os = "linux"))]
    {
        false
    }
}

/// What [`confine_to_local_cache`] did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Placement {
    /// Narrowed to this many cores of the local domain.
    Confined(usize),
    /// Placement applies here, but fewer than half a domain's CPUs are idle:
    /// a saturated machine. The link should run one unpinned worker.
    Busy,
    /// Not applicable (one domain, a small pinned range, unknown topology).
    Unchanged,
}

/// Narrow this thread's affinity (later threads inherit it) to the first SMT
/// sibling of each core in the current CPU's last-level cache domain, when
/// at least half a domain's worth of the allowed CPUs is idle (`idle`).
pub fn confine_to_local_cache(idle: usize) -> Placement {
    #[cfg(target_os = "linux")]
    {
        linux::confine(idle)
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = idle;
        Placement::Unchanged
    }
}

#[cfg(target_os = "linux")]
mod linux {
    use std::collections::BTreeSet;

    pub(super) fn confine(idle: usize) -> super::Placement {
        confined(idle).unwrap_or(super::Placement::Unchanged)
    }

    fn confined(idle: usize) -> Option<super::Placement> {
        let allowed = current()?;
        // SAFETY: sched_getcpu takes no arguments.
        let cpu = usize::try_from(unsafe { libc::sched_getcpu() }).ok()?;
        let domain = cpu_list(&format!("/sys/devices/system/cpu/cpu{cpu}/cache/index3/shared_cpu_list"))?;
        // Only where the link would otherwise spread over two or more whole
        // domains, and only to a whole domain. On a small pinned range that
        // spans parts of two (8 CPUs over a 6-core and a 2-core domain),
        // confining one-at-a-time links measured 19% slower. Decide before
        // reading every core's siblings.
        let per_core = cpu_list(&format!("/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list"))
            .map_or(1, |siblings| siblings.len().max(1));
        let whole = domain.len() / per_core;
        if allowed.len() / per_core < 2 * whole {
            return None;
        }
        // A saturated machine: a link started where the scheduler found room
        // only if some domain has room. Otherwise it should not be pinned.
        if idle * 2 < whole {
            return Some(super::Placement::Busy);
        }
        let mut local = BTreeSet::new();
        for &cpu in domain.intersection(&allowed) {
            let first = cpu_list(&format!("/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list"))
                .and_then(|siblings| siblings.intersection(&allowed).next().copied())
                .unwrap_or(cpu);
            local.insert(first);
        }
        // First siblings only: with SMT siblings in the mask, 96 links at
        // once used 63% more CPU for the same wall time, and single links
        // on 24 CPUs lost their gain.
        let cores = local.len();
        if cores < 2 || cores < whole {
            return None;
        }
        bald_pool_topology::remember_inherited_cpus();
        // SAFETY: an all-zero cpu_set_t is valid; the kernel fills it.
        let mut before: libc::cpu_set_t = unsafe { std::mem::zeroed() };
        // SAFETY: before has exactly the size reported to the kernel.
        if unsafe { libc::sched_getaffinity(0, std::mem::size_of::<libc::cpu_set_t>(), &mut before) } != 0 {
            return None;
        }
        let _ = BEFORE.set(before);
        // SAFETY: an all-zero cpu_set_t is empty; CPU_SET stays in bounds below.
        let mut mask: libc::cpu_set_t = unsafe { std::mem::zeroed() };
        for &cpu in &local {
            if cpu >= libc::CPU_SETSIZE as usize {
                return None;
            }
            // SAFETY: cpu is below CPU_SETSIZE.
            unsafe { libc::CPU_SET(cpu, &mut mask) };
        }
        // SAFETY: mask is a valid cpu_set_t of the size passed.
        let set = unsafe { libc::sched_setaffinity(0, std::mem::size_of::<libc::cpu_set_t>(), &mask) };
        CONFINED.store(if set == 0 { cores } else { 0 }, std::sync::atomic::Ordering::Relaxed);
        (set == 0).then_some(super::Placement::Confined(cores))
    }

    static BEFORE: std::sync::OnceLock<libc::cpu_set_t> = std::sync::OnceLock::new();
    pub(super) static CONFINED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

    pub(super) fn unconfine() -> bool {
        let Some(mask) = BEFORE.get() else { return false };
        // SAFETY: mask is a valid cpu_set_t of the size passed.
        let restored = unsafe { libc::sched_setaffinity(0, std::mem::size_of::<libc::cpu_set_t>(), mask) == 0 };
        if restored {
            CONFINED.store(0, std::sync::atomic::Ordering::Relaxed);
        }
        restored
    }

    fn current() -> Option<BTreeSet<usize>> {
        // SAFETY: an all-zero cpu_set_t is valid; the kernel fills it.
        let mut mask: libc::cpu_set_t = unsafe { std::mem::zeroed() };
        // SAFETY: mask has exactly the size reported to the kernel.
        if unsafe { libc::sched_getaffinity(0, std::mem::size_of::<libc::cpu_set_t>(), &mut mask) } != 0 {
            return None;
        }
        // SAFETY: CPU_ISSET reads within the set for cpu < CPU_SETSIZE.
        Some((0..libc::CPU_SETSIZE as usize).filter(|&cpu| unsafe { libc::CPU_ISSET(cpu, &mask) }).collect())
    }

    fn cpu_list(path: &str) -> Option<BTreeSet<usize>> {
        parse(&std::fs::read_to_string(path).ok()?)
    }

    pub(super) fn parse(list: &str) -> Option<BTreeSet<usize>> {
        let mut cpus = BTreeSet::new();
        for part in list.trim().split(',').filter(|part| !part.is_empty()) {
            let (first, last): (usize, usize) = match part.split_once('-') {
                Some((first, last)) => (first.trim().parse().ok()?, last.trim().parse().ok()?),
                None => {
                    let cpu = part.trim().parse().ok()?;
                    (cpu, cpu)
                }
            };
            if last < first {
                return None;
            }
            cpus.extend(first..=last);
        }
        Some(cpus)
    }

    #[cfg(test)]
    mod tests {
        #[test]
        fn parses_cpu_lists() {
            assert_eq!(super::parse("0-5,48-53\n").unwrap().len(), 12);
            assert_eq!(super::parse("3").unwrap().into_iter().collect::<Vec<_>>(), [3]);
            assert!(super::parse("5-2").is_none());
            assert!(super::parse("x").is_none());
        }
    }
}
