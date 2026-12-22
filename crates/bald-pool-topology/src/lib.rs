use std::num::NonZeroUsize;

fn count(n: usize) -> NonZeroUsize {
    NonZeroUsize::new(n).unwrap_or(NonZeroUsize::MIN)
}

/// What happened when performance-core placement was considered.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PerformancePlacement {
    /// Topology was inspected without changing affinity.
    NotAttempted,
    /// This host or the caller's affinity exposes no usable performance cores.
    Unavailable,
    /// The current affinity was already confined to performance cores.
    AlreadyApplied,
    /// Affinity was changed and the kernel-reported result was verified.
    Applied,
    /// Affinity could not be changed or its result could not be verified.
    Failed,
}

/// The CPUs that this process can actually schedule on at one point in time.
///
/// Counts are captured together so routing cannot combine a pre-placement CPU
/// count with a post-placement core classification.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TopologySnapshot {
    logical_cpus: NonZeroUsize,
    logical_per_core: NonZeroUsize,
    performance_cores: Option<NonZeroUsize>,
    placement: PerformancePlacement,
}

impl TopologySnapshot {
    /// Inspect the current affinity without changing it.
    pub fn current() -> Self {
        current_topology().capped(cpu_budget())
    }

    /// Prefer performance cores, then report the affinity the kernel applied.
    pub fn place_on_performance_cores() -> Self {
        if bald_execution::embedded() { Self::current() } else { placed_topology().capped(cpu_budget()) }
    }

    /// Prefer a performance CPU on a dedicated helper thread. It exits
    /// after this task, so keep both the inherited mask for child tools
    /// and the cached CPU budget for workers untouched.
    pub fn prefer_performance_core_for_helper() {
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        if let Some(preferred) = performance_cpu_mask()
            && let Some(current) = CpuMask::current()
            && !current.is_subset_of(&preferred)
        {
            let desired = current.intersection(&preferred);
            if desired.first().is_some() {
                let _ = sched_setaffinity(Pid::from_raw(0), &desired.0);
            }
        }
    }

    /// On a quiet hybrid host, place a single link with an explicit limit.
    /// Require the full online CPU set and room even if every fast core has SMT.
    #[cfg(target_os = "linux")]
    pub fn prefer_performance_cores_for_limit(workers: usize) {
        if !bald_execution::embedded()
            && bald_cache_domain::quiet(2)
            && let Ok(list) = std::fs::read_to_string("/sys/devices/system/cpu/online")
            && let Some(online) = parse_cpu_list(&list)
            && let Some(current) = CpuMask::current()
            && full_capacity(&current, &online, cpu_budget()).is_some_and(|n| n.get() == current.count())
        {
            bald_exiting::register_linking();
            Self::prefer_performance_cores_for_pool(workers.saturating_mul(2));
        }
    }

    /// A one-shot ELF link with a preselected pool skips the normal placement
    /// in the pool builder. Keep every worker runnable when preferring the
    /// performance cores. Large links that asked for both core types keep them.
    /// Call after joining the build, so concurrent links can see each other.
    /// They finish sooner sharing the full mask. Discount previous teardowns
    /// when checking for other work, as for cache-domain placement.
    #[cfg(target_os = "linux")]
    pub fn prefer_performance_cores_for_pool(minimum: usize) {
        if !bald_execution::embedded()
            && !EFFICIENCY_CORES_WELCOME.load(std::sync::atomic::Ordering::Relaxed)
            && linux_hybrid_host()
            && let Some(current) = CpuMask::current()
            && bald_exiting::other_links() == 0
            && let Some(leaving) = bald_exiting::tearing_down()
            && bald_cache_domain::quiet(current.count() / 4 + leaving)
        {
            place_performance_cores(current, minimum);
        }
    }

    /// At most `cpus` workers' worth of CPUs, whatever the affinity mask
    /// allows: a cgroup quota (`docker --cpus=2`, systemd `CPUQuota=`) grants
    /// less CPU time than the mask has CPUs, and the extra workers would only
    /// be throttled.
    fn capped(mut self, cpus: NonZeroUsize) -> Self {
        let cap = bald_execution::maximum().map_or(cpus, |limit| cpus.min(limit));
        self.logical_cpus = self.logical_cpus.min(cap);
        self.performance_cores = self.performance_cores.map(|cores| cores.min(cap));
        self
    }

    /// Prefer the requested budget of 16–32 physical cores on homogeneous SMT hosts.
    /// Call before creating workers, which inherit the calling thread's mask.
    /// Explicit thread choices and workload eligibility belong to the caller.
    pub fn prefer_distinct_physical_cores(cores: usize) {
        if bald_execution::embedded() {
            return;
        }
        let _ = cores;
        #[cfg(target_os = "linux")]
        {
            // Hybrid placement has its own measured policy. Keep at least
            // sixteen runnable cores for the large-link worker pools.
            if performance_cpu_mask().is_some() {
                return;
            }
            let Some(current) = CpuMask::current() else {
                return;
            };
            if logical_per_core(&current) == NonZeroUsize::MIN {
                return;
            }
            let Some(desired) = distinct_core_mask(&current, cores.clamp(16, 32), thread_siblings) else {
                return;
            };
            if desired.count() >= 16 && desired.count() < current.count() {
                // This only narrows the inherited mask. Subsequent pool sizing
                // takes a new kernel snapshot, including when installation fails.
                let _ = desired.set_current();
            }
        }
    }

    /// [`Self::prefer_distinct_physical_cores`] for the output write alone
    /// (bound by page-cache locks): until [`Self::enter_output_placement`],
    /// workers spread over every physical core.
    pub fn prefer_distinct_physical_cores_for_output(cores: usize) {
        if bald_execution::embedded() {
            return;
        }
        let _ = cores;
        #[cfg(target_os = "linux")]
        {
            if performance_cpu_mask().is_some() {
                // A hybrid host keeps small links on its performance cores, where
                // efficiency cores only straggle, but a giant link's front end is
                // throughput-bound.
                EFFICIENCY_CORES_WELCOME.store(true, std::sync::atomic::Ordering::Relaxed);
                return;
            }
            let Some(current) = CpuMask::current() else {
                return;
            };
            if logical_per_core(&current) == NonZeroUsize::MIN {
                return;
            }
            // Both selections take each core's first CPU in ascending order,
            // so the write's is a prefix of the front end's: read the sysfs
            // topology once rather than once per selection.
            let Some(front) = distinct_core_mask(&current, usize::MAX, thread_siblings) else {
                return;
            };
            let output = front.prefix(cores.clamp(16, 32));
            if output.count() < 16 || output.count() >= current.count() {
                return;
            }
            if front.count() > output.count() && front.set_current() {
                let _ = OUTPUT_MASK.set(output);
            } else {
                let _ = output.set_current();
            }
        }
    }

    /// On a hybrid host, run on every allowed core, efficiency cores included,
    /// counting one worker per core. Other hosts are unaffected.
    pub fn welcome_efficiency_cores() {
        #[cfg(target_os = "linux")]
        if bald_execution::embedded() {
            return;
        }
        #[cfg(target_os = "linux")]
        if performance_cpu_mask().is_some() {
            EFFICIENCY_CORES_WELCOME.store(true, std::sync::atomic::Ordering::Relaxed);
        }
    }

    /// On a hybrid host whose automatic placement kept the link on its
    /// performance cores, let the pools created from now on run on every CPU
    /// the process started with, one worker per core. Returns that worker
    /// count; `None` elsewhere, and when nothing was narrowed.
    pub fn reopen_efficiency_cores() -> Option<NonZeroUsize> {
        #[cfg(target_os = "linux")]
        if !bald_execution::embedded() && performance_cpu_mask().is_some() {
            let mut mask = CpuMask::empty();
            for &cpu in INHERITED.get()?.as_ref()? {
                mask.insert(cpu);
            }
            if mask.count() <= CpuMask::current()?.count() || !mask.set_current() {
                return None;
            }
            EFFICIENCY_CORES_WELCOME.store(true, std::sync::atomic::Ordering::Relaxed);
            return Some(current_topology().physical_cores());
        }
        None
    }

    /// Run the whole link on one last-level-cache domain (see [`bald_cache_domain::largest`]) while the host
    /// is otherwise idle: on a Ryzen 9 7950X3D, its 96 MB-cache CCD with SMT linked rustc's driver 7% faster,
    /// mid-sized Rust and C++ links 7-12%, small ones 3-13%. A busy host keeps both dies for the links running
    /// beside this one; an earlier link's teardown does not make it busy (`bald_exiting`). A host too busy for
    /// all allowed CPUs is too busy for any domain: check that before reading the cache topology (three sysfs
    /// files per domain, ~10 us each). Call before creating workers, which inherit the calling thread's mask.
    pub fn prefer_cache_domain() {
        #[cfg(target_os = "linux")]
        if !bald_execution::embedded()
            && performance_cpu_mask().is_none()
            && let Some(current) = CpuMask::current()
            && let leaving = bald_exiting::tearing_down().unwrap_or(0)
            && bald_cache_domain::quiet(current.count() / 4 + leaving)
            && let Some(domain) = largest_cache(&current)
            && bald_cache_domain::quiet(domain.count() / 4 + leaving)
        {
            domain.set_all_threads();
        }
    }

    /// Narrow every thread to the placement the output write prefers, if
    /// [`Self::prefer_distinct_physical_cores_for_output`] deferred one.
    /// Otherwise an output of [`SINGLE_CACHE_OUTPUT`] bytes or more is written
    /// on one last-level-cache domain (see [`bald_cache_domain::largest`]).
    /// Threads created afterwards inherit it from their creator.
    pub fn enter_output_placement(output_bytes: u64) {
        #[cfg(target_os = "linux")]
        if bald_execution::embedded() {
            return;
        }
        #[cfg(not(target_os = "linux"))]
        let _ = output_bytes;
        #[cfg(target_os = "linux")]
        match OUTPUT_MASK.get() {
            Some(mask) => mask.set_all_threads(),
            None if output_bytes >= SINGLE_CACHE_OUTPUT => {
                if let Some(domain) = CpuMask::current().and_then(|current| largest_cache(&current)) {
                    domain.set_all_threads();
                }
            }
            None => {}
        }
    }

    pub fn logical_cpus(self) -> usize {
        self.logical_cpus.get()
    }

    pub fn logical_per_core(self) -> usize {
        self.logical_per_core.get()
    }

    pub fn performance_cores(self) -> Option<usize> {
        self.performance_cores.map(NonZeroUsize::get)
    }

    #[cfg(all(test, target_os = "linux"))]
    fn placement(self) -> PerformancePlacement {
        self.placement
    }

    /// Physical cores suitable for the default non-SMT pool.
    pub fn physical_cores(self) -> NonZeroUsize {
        self.performance_cores
            .unwrap_or_else(|| self.logical_cpus.div_ceil(self.logical_per_core))
            .min(self.logical_cpus)
    }

    /// Logical workers that can run under the captured affinity.
    pub fn worker_capacity(self) -> NonZeroUsize {
        self.performance_cores
            .map(|cores| cores.saturating_mul(self.logical_per_core))
            .unwrap_or(self.logical_cpus)
            .min(self.logical_cpus)
    }

    fn new(
        logical_cpus: usize,
        logical_per_core: usize,
        performance_cores: Option<usize>,
        placement: PerformancePlacement,
    ) -> Self {
        Self {
            logical_cpus: count(logical_cpus),
            logical_per_core: count(logical_per_core),
            performance_cores: performance_cores.map(count),
            placement,
        }
    }
}

fn available_parallelism() -> NonZeroUsize {
    std::thread::available_parallelism().unwrap_or(NonZeroUsize::MIN)
}

/// The CPUs this process may use, cgroup CPU quota included, read once: std
/// reads the quota from the cgroup files on every call.
fn cpu_budget() -> NonZeroUsize {
    static BUDGET: bald_par::Once<NonZeroUsize> = bald_par::Once::new();
    *BUDGET.get_or_init(available_parallelism)
}

/// CPUs this process may use now: the current affinity mask, capped by the
/// CPU quota read once per process (re-reading the cgroup files costs five
/// opens a call).
pub fn usable_cpus() -> NonZeroUsize {
    #[cfg(target_os = "linux")]
    if let Some(mask) = CpuMask::current() {
        return count(mask.count()).min(cpu_budget());
    }
    count(bald_execution::allowed_cpus()).min(cpu_budget())
}

#[cfg(target_os = "macos")]
fn current_topology() -> TopologySnapshot {
    TopologySnapshot::new(
        available_parallelism().get(),
        1,
        bald_macos_perflevels::performance_cores(),
        PerformancePlacement::NotAttempted,
    )
}

#[cfg(target_os = "macos")]
fn placed_topology() -> TopologySnapshot {
    current_topology()
}

#[cfg(not(any(target_os = "macos", target_os = "linux")))]
fn current_topology() -> TopologySnapshot {
    // Windows: the affinity mask's CPUs. Links confined to 16 of 48 CPUs ran
    // 8-12% slower with std's count of every CPU, 48 workers, than with 16.
    TopologySnapshot::new(bald_execution::allowed_cpus(), 1, None, PerformancePlacement::NotAttempted)
}

#[cfg(not(any(target_os = "macos", target_os = "linux")))]
fn placed_topology() -> TopologySnapshot {
    current_topology()
}

#[cfg(target_os = "linux")]
use nix::{
    sched::{CpuSet, sched_getaffinity, sched_setaffinity},
    unistd::Pid,
};

/// A Linux CPU affinity mask.
#[cfg(target_os = "linux")]
pub struct CpuMask(CpuSet);

// Unit proofs use six CPUs or substitute a window across a mask word.
#[cfg(target_os = "linux")]
#[inline(always)]
fn mask_cpus() -> std::ops::Range<usize> {
    let width = if cfg!(all(kani, test)) { 6 } else { CpuSet::count() };
    0..width
}

/// The CPUs this process was started with, captured before bald first
/// narrows its own affinity.
#[cfg(target_os = "linux")]
static INHERITED: bald_par::Once<Option<Vec<usize>>> = bald_par::Once::new();

#[cfg(target_os = "linux")]
fn remember_inherited() {
    INHERITED.get_or_init(|| {
        let mask = CpuMask::current()?;
        Some((0..CpuSet::count()).filter(|&cpu| mask.contains(cpu)).collect())
    });
}

/// Record the CPUs the process started with before another crate narrows
/// its affinity, so [`inherited_cpus`] still reports them to spawned tools.
pub fn remember_inherited_cpus() {
    #[cfg(target_os = "linux")]
    remember_inherited();
}

/// Logical CPUs and physical cores in the kernel affinity mask, without
/// CPU-quota capping. Unknown topology remains distinct from a measured mask.
pub fn affinity_topology() -> Option<(usize, usize)> {
    #[cfg(target_os = "linux")]
    {
        let current = CpuMask::current()?;
        mask_topology(&current, thread_siblings)
    }
    #[cfg(not(target_os = "linux"))]
    {
        None
    }
}

#[cfg(target_os = "linux")]
fn mask_topology(current: &CpuMask, siblings: impl FnMut(usize) -> Option<CpuMask>) -> Option<(usize, usize)> {
    let cores = distinct_core_mask(current, usize::MAX, siblings)?;
    Some((current.count(), cores.count()))
}

/// The CPUs the process was started with, if bald has since narrowed its
/// own affinity (to the performance cores, say). Compilers and other tools
/// it starts should run on these, not inherit bald's own placement.
pub fn inherited_cpus() -> Option<&'static [usize]> {
    #[cfg(target_os = "linux")]
    {
        INHERITED.get()?.as_deref()
    }
    #[cfg(not(target_os = "linux"))]
    {
        None
    }
}

#[cfg(target_os = "linux")]
impl CpuMask {
    fn empty() -> Self {
        Self(CpuSet::new())
    }

    #[inline]
    pub fn current() -> Option<Self> {
        sched_getaffinity(Pid::from_raw(0)).ok().map(Self)
    }

    fn set_thread(&self, tid: nix::libc::pid_t) -> bool {
        remember_inherited();
        sched_setaffinity(Pid::from_raw(tid), &self.0).is_ok()
    }

    fn set_current(&self) -> bool {
        self.set_thread(0)
    }

    /// Apply this mask to every thread of the process.
    fn set_all_threads(&self) {
        let Ok(tasks) = std::fs::read_dir("/proc/self/task") else {
            return;
        };
        for task in tasks.flatten() {
            if let Some(tid) = task.file_name().to_str().and_then(|t| t.parse().ok()) {
                let _ = self.set_thread(tid);
            }
        }
    }

    fn insert(&mut self, cpu: usize) {
        self.0.set(cpu).expect("CPU index within mask");
    }

    #[inline]
    pub fn contains(&self, cpu: usize) -> bool {
        self.0.is_set(cpu).expect("CPU index within mask")
    }

    fn count(&self) -> usize {
        // A fixed-size inner loop lets LLVM reuse each mask word across bit tests.
        // Proofs can substitute a smaller, unaligned window of CPUs.
        const WIDTH: usize = if cfg!(all(kani, test)) { 1 } else { std::ffi::c_ulong::BITS as usize };
        mask_cpus().step_by(WIDTH).map(|base| (0..WIDTH).filter(|&bit| self.contains(base + bit)).count()).sum()
    }

    /// The first `count` CPUs of this mask.
    fn prefix(&self, count: usize) -> Self {
        let mut out = Self::empty();
        for cpu in (0..CpuSet::count()).filter(|&cpu| self.contains(cpu)).take(count) {
            out.insert(cpu);
        }
        out
    }

    fn first(&self) -> Option<usize> {
        (0..CpuSet::count()).find(|&cpu| self.contains(cpu))
    }

    fn intersection(&self, other: &Self) -> Self {
        let mut out = Self::empty();
        for cpu in mask_cpus() {
            if self.contains(cpu) && other.contains(cpu) {
                out.insert(cpu);
            }
        }
        out
    }

    fn is_subset_of(&self, other: &Self) -> bool {
        (0..CpuSet::count()).all(|cpu| !self.contains(cpu) || other.contains(cpu))
    }
}

/// Decode the comma-separated CPU ranges reported by Linux sysfs.
#[cfg(target_os = "linux")]
#[inline]
pub fn cpu_ranges(input: &str) -> impl Iterator<Item = Option<std::ops::RangeInclusive<usize>>> + '_ {
    input.trim().split(',').filter(|part| !part.is_empty()).map(|part| {
        let (first, last) = if let Some((first, last)) = part.split_once('-') {
            (first.trim().parse().ok()?, last.trim().parse().ok()?)
        } else {
            let cpu = part.trim().parse().ok()?;
            (cpu, cpu)
        };
        (first <= last).then_some(first..=last)
    })
}

/// Parse a sysfs CPU list into a mask; `None` if malformed, empty or out of range.
#[cfg(target_os = "linux")]
pub fn parse_cpu_list(input: &str) -> Option<CpuMask> {
    let mut mask = CpuMask::empty();
    let mut count = 0;
    for range in cpu_ranges(input) {
        let range = range?;
        if *range.end() >= CpuSet::count() {
            return None;
        }
        for cpu in range {
            if !mask.contains(cpu) {
                count += 1;
                mask.insert(cpu);
            }
        }
    }
    (count != 0).then_some(mask)
}

/// Output size from which the write runs on one last-level-cache domain.
/// Every first store to a page of a fresh ext4 output takes the file's
/// page-cache and buffer locks; spinning on them from two CCDs of a Ryzen 9
/// 7950X3D bounced each lock between dies. Writing on the 96 MB-cache CCD
/// (with SMT) took mold's debug link from 221 to 175 ms (-22%), 4.7 MB
/// outputs 10%, Zed's debug link 1.2%; Bevy's dylib and rustc's driver were
/// unchanged, and below about 1 MB re-pinning cost more than it saved.
pub const SINGLE_CACHE_OUTPUT: u64 = 4 << 20;

/// [`bald_cache_domain::largest`] of `current`, as a mask.
#[cfg(target_os = "linux")]
fn largest_cache(current: &CpuMask) -> Option<CpuMask> {
    let cpus: Vec<usize> = (0..CpuSet::count()).filter(|&cpu| current.contains(cpu)).collect();
    let mut domain = CpuMask::empty();
    for cpu in bald_cache_domain::largest(&cpus, bald_cache_domain::l3)? {
        domain.insert(cpu);
    }
    Some(domain)
}

/// The output write's placement, deferred until it begins.
#[cfg(target_os = "linux")]
static OUTPUT_MASK: bald_par::Once<CpuMask> = bald_par::Once::new();

#[cfg(target_os = "linux")]
fn distinct_core_mask(
    current: &CpuMask,
    maximum: usize,
    mut siblings: impl FnMut(usize) -> Option<CpuMask>,
) -> Option<CpuMask> {
    let mut selected = CpuMask::empty();
    let mut seen = CpuMask::empty();
    for cpu in mask_cpus() {
        if !current.contains(cpu) || seen.contains(cpu) {
            continue;
        }
        let group = siblings(cpu)?.intersection(current);
        // Fail closed on incomplete or inconsistent topology rather than
        // accidentally selecting two siblings or dropping an unknown core.
        if !group.contains(cpu) || group.intersection(&seen).count() != 0 {
            return None;
        }
        selected.insert(cpu);
        // The caller prices overlap needs and the output's allocation state.
        if selected.count() == maximum {
            break;
        }
        for member in mask_cpus() {
            if group.contains(member) {
                seen.insert(member);
            }
        }
    }
    Some(selected)
}

/// Number of logical performance CPUs if the caller can use the whole set.
/// A machine-wide link count cannot tell which links share a smaller mask.
#[cfg(target_os = "linux")]
pub fn unrestricted_performance_cpus() -> Option<NonZeroUsize> {
    full_capacity(&CpuMask::current()?, &performance_cpu_mask()?, cpu_budget())
}

#[cfg(target_os = "linux")]
fn full_capacity(current: &CpuMask, preferred: &CpuMask, quota: NonZeroUsize) -> Option<NonZeroUsize> {
    let cores = preferred.count();
    if cores > quota.get() || !preferred.is_subset_of(current) {
        return None;
    }
    NonZeroUsize::new(cores)
}

#[cfg(target_os = "linux")]
fn performance_cpu_mask() -> Option<CpuMask> {
    if !linux_hybrid_host() {
        return None;
    }
    parse_cpu_list(&std::fs::read_to_string("/sys/devices/cpu_core/cpus").ok()?)
}

#[cfg(target_os = "linux")]
static LINUX_HYBRID_HOST: bald_par::Once<bool> = bald_par::Once::new();

/// Read an earlier hybrid-host decision without probing files or affinity.
pub fn cached_linux_hybrid_host() -> Option<bool> {
    #[cfg(target_os = "linux")]
    {
        LINUX_HYBRID_HOST.get().copied()
    }
    #[cfg(not(target_os = "linux"))]
    {
        Some(false)
    }
}

/// Whether Linux exposes distinct performance and efficiency CPU sets.
/// This hardware fact survives placement that deliberately welcomes both.
/// Other platforms keep their existing snapshot classification.
pub fn linux_hybrid_host() -> bool {
    #[cfg(target_os = "linux")]
    {
        *LINUX_HYBRID_HOST.get_or_init(|| std::path::Path::new("/sys/devices/cpu_atom/cpus").exists())
    }
    #[cfg(not(target_os = "linux"))]
    {
        false
    }
}

#[cfg(target_os = "linux")]
fn thread_siblings(cpu: usize) -> Option<CpuMask> {
    parse_cpu_list(&bald_cache_domain::cpu_file(cpu, "topology/thread_siblings_list")?)
}

#[cfg(target_os = "linux")]
fn logical_per_core(mask: &CpuMask) -> NonZeroUsize {
    mask.first()
        .and_then(thread_siblings)
        .map_or(NonZeroUsize::MIN, |siblings| count(siblings.intersection(mask).count()))
}

#[cfg(target_os = "linux")]
enum AffinityInstall {
    Rejected,
    AcceptedUnverified,
    Verified(CpuMask),
}

#[cfg(target_os = "linux")]
struct PlacementResolution {
    actual: CpuMask,
    performance_only: bool,
    placement: PerformancePlacement,
}

#[cfg(target_os = "linux")]
fn resolve_performance_placement(
    current: CpuMask,
    preferred: Option<CpuMask>,
    minimum: usize,
    install: impl FnOnce(&CpuMask) -> AffinityInstall,
) -> PlacementResolution {
    let Some(preferred) = preferred else {
        return PlacementResolution {
            actual: current,
            performance_only: false,
            placement: PerformancePlacement::Unavailable,
        };
    };
    if current.is_subset_of(&preferred) {
        return PlacementResolution {
            actual: current,
            performance_only: true,
            placement: PerformancePlacement::AlreadyApplied,
        };
    }
    let desired = current.intersection(&preferred);
    if desired.count() < minimum.max(1) {
        return PlacementResolution {
            actual: current,
            performance_only: false,
            placement: PerformancePlacement::Unavailable,
        };
    }
    match install(&desired) {
        AffinityInstall::Rejected => {
            PlacementResolution { actual: current, performance_only: false, placement: PerformancePlacement::Failed }
        }
        // The kernel accepted `desired`; retain that conservative requested
        // width, but do not claim performance-core placement without a readback.
        AffinityInstall::AcceptedUnverified => {
            PlacementResolution { actual: desired, performance_only: false, placement: PerformancePlacement::Failed }
        }
        AffinityInstall::Verified(actual) if actual.count() != 0 && actual.is_subset_of(&preferred) => {
            PlacementResolution { actual, performance_only: true, placement: PerformancePlacement::Applied }
        }
        AffinityInstall::Verified(actual) => PlacementResolution {
            actual: if actual.count() == 0 { current } else { actual },
            performance_only: false,
            placement: PerformancePlacement::Failed,
        },
    }
}

#[cfg(target_os = "linux")]
fn snapshot_from_resolution(resolution: PlacementResolution) -> TopologySnapshot {
    let logical_cpus = count(resolution.actual.count());
    let logical_per_core = logical_per_core(&resolution.actual);
    let performance_cores = resolution.performance_only.then_some(logical_cpus.div_ceil(logical_per_core));
    TopologySnapshot { logical_cpus, logical_per_core, performance_cores, placement: resolution.placement }
}

#[cfg(target_os = "linux")]
fn current_topology() -> TopologySnapshot {
    // With the efficiency cores in play, one worker per core: they have no SMT
    // siblings, so the first CPU's sibling count would halve the pool.
    if EFFICIENCY_CORES_WELCOME.load(std::sync::atomic::Ordering::Relaxed)
        && let Some(cores) =
            CpuMask::current().and_then(|current| distinct_core_mask(&current, usize::MAX, thread_siblings))
    {
        return TopologySnapshot::new(cores.count(), 1, None, PerformancePlacement::NotAttempted);
    }
    let Some(current) = CpuMask::current() else {
        return TopologySnapshot::new(available_parallelism().get(), 1, None, PerformancePlacement::NotAttempted);
    };
    let performance_only = performance_cpu_mask().as_ref().is_some_and(|preferred| current.is_subset_of(preferred));
    let placement =
        if performance_only { PerformancePlacement::AlreadyApplied } else { PerformancePlacement::NotAttempted };
    snapshot_from_resolution(PlacementResolution { actual: current, performance_only, placement })
}

/// Set for giant links on hybrid hosts: run on every allowed core.
#[cfg(target_os = "linux")]
static EFFICIENCY_CORES_WELCOME: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

#[cfg(target_os = "linux")]
fn placed_topology() -> TopologySnapshot {
    if EFFICIENCY_CORES_WELCOME.load(std::sync::atomic::Ordering::Relaxed) {
        return current_topology();
    }
    let Some(current) = CpuMask::current() else {
        return TopologySnapshot::new(available_parallelism().get(), 1, None, PerformancePlacement::Failed);
    };
    snapshot_from_resolution(place_performance_cores(current, 1))
}

#[cfg(target_os = "linux")]
fn place_performance_cores(current: CpuMask, minimum: usize) -> PlacementResolution {
    resolve_performance_placement(current, performance_cpu_mask(), minimum, |desired| {
        if !desired.set_current() {
            return AffinityInstall::Rejected;
        }
        CpuMask::current().map_or(AffinityInstall::AcceptedUnverified, AffinityInstall::Verified)
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn a_cpu_quota_caps_the_worker_counts() {
        let snapshot = TopologySnapshot::new(32, 2, Some(16), PerformancePlacement::NotAttempted);
        let capped = snapshot.capped(count(2));
        assert_eq!(capped.logical_cpus(), 2);
        assert_eq!(capped.performance_cores(), Some(2));
        assert_eq!(snapshot.capped(count(64)).logical_cpus(), 32);
    }
    #[test]
    fn missing_counts_still_provide_one_worker() {
        for cores in [None, Some(0)] {
            let topology = TopologySnapshot::new(0, 0, cores, PerformancePlacement::Unavailable).capped(count(0));
            assert_eq!(topology.logical_cpus(), 1);
            assert_eq!(topology.logical_per_core(), 1);
            assert_eq!(topology.physical_cores(), NonZeroUsize::MIN);
            assert_eq!(topology.worker_capacity(), NonZeroUsize::MIN);
        }
    }
    #[cfg(target_os = "linux")]
    #[test]
    fn distinct_cores_stay_inside_the_inherited_mask() {
        let current = parse_cpu_list("1,3,8-9").unwrap();
        let selected = distinct_core_mask(&current, 32, |cpu| {
            parse_cpu_list(match cpu {
                1 => "0-1",
                3 => "2-3",
                8 => "8-9",
                _ => panic!("already-seen sibling was queried"),
            })
        })
        .unwrap();
        assert_eq!(selected.count(), 3);
        assert!(selected.is_subset_of(&current));
        assert!(selected.contains(1) && selected.contains(3) && selected.contains(8));
    }
    #[cfg(target_os = "linux")]
    #[test]
    fn incomplete_or_inconsistent_siblings_do_not_produce_a_mask() {
        let current = parse_cpu_list("0-3").unwrap();
        assert!(distinct_core_mask(&current, 32, |_| None).is_none());
        assert!(distinct_core_mask(&current, 32, |_| parse_cpu_list("1-3")).is_none());
        assert!(
            distinct_core_mask(&current, 32, |cpu| { parse_cpu_list(if cpu == 0 { "0-1" } else { "1-3" }) }).is_none()
        );
    }
    #[cfg(target_os = "linux")]
    #[test]
    fn distinct_core_budget_keeps_at_most_32_cores() {
        let current = parse_cpu_list("0-79").unwrap();
        let selected =
            distinct_core_mask(&current, 32, |cpu| parse_cpu_list(&format!("{}-{}", cpu & !1, (cpu & !1) + 1)))
                .unwrap();
        assert_eq!(selected.count(), 32);
        assert!(selected.is_subset_of(&current));
        assert!(selected.contains(62));
        assert!(!selected.contains(63) && !selected.contains(64));
        let selected =
            distinct_core_mask(&current, 16, |cpu| parse_cpu_list(&format!("{}-{}", cpu & !1, (cpu & !1) + 1)))
                .unwrap();
        assert_eq!(selected.count(), 16);
        assert!(selected.is_subset_of(&current));
        assert!(selected.contains(30) && !selected.contains(31) && !selected.contains(32));
    }
    #[cfg(target_os = "linux")]
    #[test]
    fn placement_does_not_change_the_calling_threads_parent_mask() {
        let before = CpuMask::current().unwrap();
        std::thread::spawn(|| {
            let before = CpuMask::current().unwrap();
            TopologySnapshot::prefer_distinct_physical_cores(32);
            let after = CpuMask::current().unwrap();
            assert!(after.count() > 0 && after.is_subset_of(&before));
            assert!(after.count() == before.count() || (16..=32).contains(&after.count()));
        })
        .join()
        .unwrap();
        let after = CpuMask::current().unwrap();
        assert!(before.is_subset_of(&after) && after.is_subset_of(&before));
    }
    #[test]
    fn capacity_uses_the_captured_affinity() {
        let topology = TopologySnapshot::new(16, 2, Some(8), PerformancePlacement::Applied);
        assert_eq!(topology.physical_cores().get(), 8);
        assert_eq!(topology.worker_capacity().get(), 16);
        let fallback = TopologySnapshot::new(32, 2, None, PerformancePlacement::Failed);
        assert_eq!(fallback.physical_cores().get(), 16);
        assert_eq!(fallback.worker_capacity().get(), 32);
    }
    #[cfg(target_os = "linux")]
    fn mask(cpus: &[usize]) -> CpuMask {
        let mut mask = CpuMask::empty();
        for &cpu in cpus {
            mask.insert(cpu);
        }
        mask
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn counts_bits_through_the_last_mask_word() {
        let capacity = CpuSet::count();
        let word = std::ffi::c_ulong::BITS as usize;
        assert_eq!(CpuMask::empty().count(), 0);
        assert_eq!(mask(&[0, word - 1, word, capacity - 1]).count(), 4);
        assert_eq!(parse_cpu_list(&format!("0-{}", capacity - 1)).unwrap().count(), capacity);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn crossing_sibling_pairs_in_full_affinity_mask() {
        let word = std::ffi::c_ulong::BITS as usize;
        let cpus = [word - 2, word - 1, word, word + 1];
        for high in [[word, word + 1], [word + 1, word]] {
            let pairs = [[word - 2, high[0]], [word - 1, high[1]]];
            for bits in 0u8..16 {
                let mut allowed = CpuMask::empty();
                for (i, cpu) in cpus.into_iter().enumerate() {
                    if bits & (1 << i) != 0 {
                        allowed.insert(cpu);
                    }
                }
                let mut heads: Vec<_> =
                    pairs.iter().filter_map(|pair| pair.iter().copied().find(|&cpu| allowed.contains(cpu))).collect();
                heads.sort_unstable();
                for cap in [1, 2, usize::MAX] {
                    let selected = distinct_core_mask(&allowed, cap, |cpu| {
                        pairs.iter().find(|pair| pair.contains(&cpu)).map(|pair| mask(pair))
                    })
                    .unwrap();
                    let expected = &heads[..cap.min(heads.len())];
                    for cpu in 0..nix::sched::CpuSet::count() {
                        assert_eq!(selected.contains(cpu), expected.contains(&cpu));
                    }
                }
            }
        }
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn affinity_shape_preserves_wide_and_partly_paired_masks() {
        let snapshot = TopologySnapshot::new(96, 2, None, PerformancePlacement::NotAttempted);
        assert_eq!(snapshot.capped(count(32)).logical_cpus(), 32);
        for (cpus, expected) in [("0-95", (96, 48)), ("0-31", (32, 16)), ("0-23,32,34,36,38,40,42,44,46", (32, 20))] {
            let current = parse_cpu_list(cpus).unwrap();
            let shape = mask_topology(&current, |cpu| parse_cpu_list(&format!("{}-{}", cpu & !1, (cpu & !1) + 1)));
            assert_eq!(shape, Some(expected));
        }
    }
    #[cfg(target_os = "linux")]
    #[test]
    fn full_capacity_requires_every_cpu_and_enough_quota() {
        let preferred = mask(&[0, 1, 2, 3]);
        let capacity = |allowed, quota| full_capacity(&mask(allowed), &preferred, count(quota));
        assert_eq!(capacity(&[0, 1, 2, 3, 4, 5], 8), Some(count(4)));
        let host = mask(&[0, 1, 2, 3, 4, 5]);
        assert_eq!(full_capacity(&host, &host, count(4)), None);
        assert_eq!(capacity(&[0, 1, 2, 3], 4), Some(count(4)));
        assert_eq!(capacity(&[0, 1, 2, 3], 2), None);
        assert_eq!(capacity(&[1, 2, 4, 5], 8), None);
        assert_eq!(capacity(&[1, 2], 8), None);
        assert_eq!(capacity(&[4, 5], 8), None);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn fixed_pool_must_fit_the_allowed_performance_cpus() {
        // CPU 0 is outside the inherited mask. Only two of the four
        // performance CPUs are available to this process.
        let place = |workers| {
            resolve_performance_placement(mask(&[1, 2, 4, 5]), Some(mask(&[0, 1, 2, 3])), workers, |desired| {
                assert_eq!(workers, 2);
                assert_eq!(desired.count(), 2);
                assert!(desired.contains(1) && desired.contains(2));
                AffinityInstall::Verified(mask(&[1, 2]))
            })
        };
        let applied = place(2);
        assert_eq!(applied.placement, PerformancePlacement::Applied);
        assert!(applied.performance_only);
        let skipped = place(3);
        assert_eq!(skipped.placement, PerformancePlacement::Unavailable);
        assert_eq!(skipped.actual.count(), 4);
        assert!(!skipped.performance_only);
    }
    #[cfg(target_os = "linux")]
    #[test]
    fn rejected_placement_keeps_the_verified_original_mask() {
        let resolution =
            resolve_performance_placement(mask(&[0, 1, 2, 3]), Some(mask(&[0, 1])), 1, |_| AffinityInstall::Rejected);
        let topology = snapshot_from_resolution(resolution);
        assert_eq!(topology.logical_cpus(), 4);
        assert_eq!(topology.worker_capacity().get(), 4);
        assert_eq!(topology.performance_cores(), None);
        assert_eq!(topology.placement(), PerformancePlacement::Failed);
    }
    #[cfg(target_os = "linux")]
    #[test]
    fn verified_placement_uses_the_post_syscall_mask() {
        let resolution = resolve_performance_placement(mask(&[0, 1, 2, 3]), Some(mask(&[0, 1])), 1, |_| {
            AffinityInstall::Verified(mask(&[0]))
        });
        assert_eq!(resolution.actual.count(), 1);
        assert!(resolution.performance_only);
        assert_eq!(resolution.placement, PerformancePlacement::Applied);
    }
    #[cfg(target_os = "linux")]
    #[test]
    fn parser_rejects_out_of_range_cpu_indices() {
        assert_eq!(parse_cpu_list("0,2-4").unwrap().count(), 4);
        assert!(parse_cpu_list(&CpuSet::count().to_string()).is_none());
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn current_snapshot_respects_affinity_and_cpu_budget() {
        let Some(current) = CpuMask::current() else {
            return;
        };
        assert_eq!(
            TopologySnapshot::current().logical_cpus(),
            bald_execution::limit(current.count().min(cpu_budget().get()).max(1))
        );
    }
}
