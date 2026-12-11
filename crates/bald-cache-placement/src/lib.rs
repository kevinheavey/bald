//! Keep a short link on the physical cores that share the last-level cache
//! of the CPU it starts on. Its working set is small, so spreading its
//! workers over other cache domains or onto SMT siblings only adds cache
//! traffic: on a 96-CPU EPYC with 6-core L3 domains, Firedancer's 497 links
//! one at a time took 5.2 s on one domain's cores, 6.4 s on 8 cores over two
//! domains and 8.3 s on all CPUs. Concurrent links start on different CPUs,
//! so they also spread over the domains.

/// The cores this link is confined to now, if it is.
pub fn confined() -> Option<usize> {
    #[cfg(any(target_os = "linux", windows))]
    {
        Some(platform::CONFINED.load(std::sync::atomic::Ordering::Relaxed)).filter(|&cores| cores != 0)
    }
    #[cfg(not(any(target_os = "linux", windows)))]
    {
        None
    }
}

/// Undo [`confine_to_local_cache`] for this thread (later threads inherit
/// the restored mask), when the link finds its domain crowded.
pub fn unconfine() -> bool {
    #[cfg(any(target_os = "linux", windows))]
    {
        platform::unconfine()
    }
    #[cfg(not(any(target_os = "linux", windows)))]
    {
        false
    }
}

/// Narrow this thread's affinity (later threads inherit it) to the first SMT
/// sibling of each core in the current CPU's last-level cache domain.
/// Returns that core count, or None when nothing changed.
pub fn confine_to_local_cache() -> Option<usize> {
    #[cfg(any(target_os = "linux", windows))]
    {
        platform::confine()
    }
    #[cfg(not(any(target_os = "linux", windows)))]
    {
        None
    }
}

#[cfg(target_os = "linux")]
use linux as platform;
#[cfg(windows)]
use windows as platform;

/// One logical CPU of each allowed core in `cpu`'s last-level cache domain,
/// as a group-0 mask, or None where confining does not pay: only where the
/// allowed CPUs span at least two whole domains, and only to a whole domain
/// (on a small pinned range over parts of two, confining one-at-a-time links
/// measured 19% slower). One sibling per core: with SMT siblings in the
/// mask, 96 links at once used 63% more CPU for the same wall time. The
/// sibling is `cpu`'s own (its rank within its core), so links that start on
/// different siblings use different ones: always the first siblings, 48 or
/// 96 SQLite links at once took 15% longer than unconfined, leaving the
/// other siblings idle. `domains` and `cores` are the masks of every
/// last-level cache and every physical core.
#[cfg(any(windows, test))]
fn plan(allowed: u64, cpu: u32, domains: &[u64], cores: &[u64]) -> Option<u64> {
    let bit = 1u64.checked_shl(cpu)?;
    let domain = *domains.iter().find(|&&domain| domain & bit != 0)?;
    let own = cores.iter().find(|&&core| core & bit != 0).copied().unwrap_or(bit);
    let per_core = own.count_ones().max(1);
    let rank = (own & (bit - 1)).count_ones();
    let whole = domain.count_ones() / per_core;
    if allowed.count_ones() / per_core < 2 * whole {
        return None;
    }
    let mut local = 0u64;
    for &core in cores.iter().filter(|&&core| core & domain != 0) {
        let usable = core & domain & allowed;
        // The core's allowed CPU of `cpu`'s rank, else its lowest.
        let mut ranked = usable;
        for _ in 0..rank {
            ranked &= ranked.wrapping_sub(1);
        }
        local |= if ranked != 0 { ranked } else { usable }.isolate_lowest_one();
    }
    let count = local.count_ones();
    (count >= 2 && count >= whole).then_some(local)
}

#[cfg(test)]
mod plan_tests {
    // Four 6-core, 12-thread L3 domains, as an EPYC 9254 reports them.
    fn host() -> (Vec<u64>, Vec<u64>) {
        let domains = (0..4).map(|d| 0xfffu64 << (12 * d)).collect();
        let cores = (0..24).map(|c| 0b11u64 << (2 * c)).collect();
        (domains, cores)
    }

    #[test]
    fn confines_to_the_first_siblings_of_the_local_domain() {
        let (domains, cores) = host();
        let all = (1u64 << 48) - 1;
        assert_eq!(super::plan(all, 2, &domains, &cores), Some(0x555));
        assert_eq!(super::plan(all, 30, &domains, &cores), Some(0x555 << 24));
        // A link starting on a second sibling takes the second siblings.
        assert_eq!(super::plan(all, 3, &domains, &cores), Some(0xaaa));
        assert_eq!(super::plan(all, 37, &domains, &cores), Some(0xaaa << 36));
        // A core whose second sibling is not allowed gives its first.
        assert_eq!(super::plan(all & !0x8, 1, &domains, &cores), Some(0xaa6));
    }

    #[test]
    fn leaves_small_or_partial_ranges_alone() {
        let (domains, cores) = host();
        // One domain plus part of another: not two whole domains.
        assert_eq!(super::plan(0xffff, 0, &domains, &cores), None);
        // A domain whose allowed cores fall short of a whole domain.
        let partial = (0xffu64) | (0xfff << 12) | (0xfff << 24);
        assert_eq!(super::plan(partial, 0, &domains, &cores), None);
        assert_eq!(super::plan(u64::MAX, 64, &domains, &cores), None);
    }
}

#[cfg(windows)]
mod windows {
    //! Windows: the L3 and core masks from GetLogicalProcessorInformationEx,
    //! applied to the process mask, which every later thread takes (Windows
    //! threads inherit the process's mask, not their creator's). Hosts with
    //! several processor groups are left alone.
    use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
    use windows_sys::Win32::System::SystemInformation::{
        GetLogicalProcessorInformationEx, LOGICAL_PROCESSOR_RELATIONSHIP, RelationCache, RelationProcessorCore,
        SYSTEM_LOGICAL_PROCESSOR_INFORMATION_EX,
    };
    use windows_sys::Win32::System::Threading::{
        GetActiveProcessorGroupCount, GetCurrentProcess, GetCurrentProcessorNumber, GetProcessAffinityMask,
        SetProcessAffinityMask,
    };

    pub(super) static CONFINED: AtomicUsize = AtomicUsize::new(0);
    static BEFORE: AtomicU64 = AtomicU64::new(0);

    pub(super) fn confine() -> Option<usize> {
        // SAFETY: takes no arguments.
        if unsafe { GetActiveProcessorGroupCount() } != 1 {
            return None;
        }
        let (mut process, mut system) = (0usize, 0usize);
        // SAFETY: the pseudo-handle names this process; both outputs are writable.
        if unsafe { GetProcessAffinityMask(GetCurrentProcess(), &mut process, &mut system) } == 0 {
            return None;
        }
        // SAFETY: takes no arguments.
        let cpu = unsafe { GetCurrentProcessorNumber() };
        let domains = masks(RelationCache)?;
        let cores = masks(RelationProcessorCore)?;
        let local = super::plan(process as u64, cpu, &domains, &cores)?;
        BEFORE.store(process as u64, Ordering::Relaxed);
        // SAFETY: the pseudo-handle names this process; `local` is a subset of its mask.
        if unsafe { SetProcessAffinityMask(GetCurrentProcess(), local as usize) } == 0 {
            return None;
        }
        let cores = local.count_ones() as usize;
        CONFINED.store(cores, Ordering::Relaxed);
        Some(cores)
    }

    pub(super) fn unconfine() -> bool {
        let before = BEFORE.load(Ordering::Relaxed);
        // SAFETY: the pseudo-handle names this process; `before` was its own mask.
        if before == 0 || unsafe { SetProcessAffinityMask(GetCurrentProcess(), before as usize) } == 0 {
            return false;
        }
        CONFINED.store(0, Ordering::Relaxed);
        true
    }

    /// Group-0 masks of every last-level (L3) cache, or of every core.
    fn masks(relationship: LOGICAL_PROCESSOR_RELATIONSHIP) -> Option<Vec<u64>> {
        let mut length = 0u32;
        // SAFETY: a null buffer only asks for the required length.
        unsafe { GetLogicalProcessorInformationEx(relationship, std::ptr::null_mut(), &mut length) };
        // u64 words keep the records' 8-byte alignment.
        let mut buffer = vec![0u64; (length as usize).div_ceil(8)];
        let records = buffer.as_mut_ptr().cast::<SYSTEM_LOGICAL_PROCESSOR_INFORMATION_EX>();
        // SAFETY: the buffer holds `length` bytes, as the call reports.
        if unsafe { GetLogicalProcessorInformationEx(relationship, records, &mut length) } == 0 {
            return None;
        }
        let mut masks = Vec::new();
        let mut offset = 0usize;
        while offset < length as usize {
            // SAFETY: each record starts within the filled length at an
            // 8-byte multiple, and its Size leads to the next one.
            let record =
                unsafe { &*buffer.as_ptr().cast::<u8>().add(offset).cast::<SYSTEM_LOGICAL_PROCESSOR_INFORMATION_EX>() };
            if record.Size == 0 {
                return None;
            }
            // SAFETY: the union member matches the requested relationship.
            let mask = unsafe {
                if relationship == RelationCache {
                    let cache = &record.Anonymous.Cache;
                    (cache.Level == 3 && cache.GroupCount <= 1 && cache.Anonymous.GroupMask.Group == 0)
                        .then_some(cache.Anonymous.GroupMask.Mask)
                } else {
                    let core = &record.Anonymous.Processor;
                    (core.GroupCount == 1 && core.GroupMask[0].Group == 0).then_some(core.GroupMask[0].Mask)
                }
            };
            masks.extend(mask.map(|mask| mask as u64));
            offset += record.Size as usize;
        }
        Some(masks)
    }
}

#[cfg(target_os = "linux")]
mod linux {
    use std::collections::BTreeSet;

    pub(super) fn confine() -> Option<usize> {
        let allowed = current()?;
        // SAFETY: sched_getcpu takes no arguments.
        let cpu = usize::try_from(unsafe { libc::sched_getcpu() }).ok()?;
        let domain = cpu_list(&format!("/sys/devices/system/cpu/cpu{cpu}/cache/index3/shared_cpu_list"))?;
        // Only where the link would otherwise spread over two or more whole
        // domains, and only to a whole domain. On a small pinned range that
        // spans parts of two (8 CPUs over a 6-core and a 2-core domain),
        // confining one-at-a-time links measured 19% slower. Decide before
        // reading every core's siblings.
        let siblings =
            |cpu: usize| cpu_list(&format!("/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list"));
        let own = siblings(cpu);
        let per_core = own.as_ref().map_or(1, |siblings| siblings.len().max(1));
        let whole = domain.len() / per_core;
        if allowed.len() / per_core < 2 * whole {
            return None;
        }
        // Every CPU of a core lists the same siblings, so one read per core
        // (~10 us a sysfs file) gives each of them its first allowed one.
        let (mut local, mut read) = (BTreeSet::new(), BTreeSet::new());
        for &member in domain.intersection(&allowed) {
            if read.contains(&member) {
                continue;
            }
            let core = if member == cpu { own.clone() } else { siblings(member) };
            local.insert(core.as_ref().and_then(|core| core.intersection(&allowed).next().copied()).unwrap_or(member));
            read.extend(core.into_iter().flatten());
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
        (set == 0).then_some(cores)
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
        for range in bald_pool_topology::cpu_ranges(list) {
            cpus.extend(range?);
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
