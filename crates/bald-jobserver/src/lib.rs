//! Size a link's workers to the CPUs it can have. Inside a GNU Make or Cargo
//! build (on Windows, Cargo's or make's named semaphore), a link joins the
//! build's jobserver: the recipe's own slot runs one
//! worker, and each further worker leases a token taken as the build frees
//! one. Without a jobserver, the budget is the allowed CPUs that other
//! runnable tasks leave idle. Either way a link started on a busy machine
//! widens as capacity returns, instead of fixing one width at startup.
#[cfg(target_os = "linux")]
mod load;
#[cfg(windows)]
mod windows;
use std::io::Write as _;

/// This link's admission budget. Dropping it returns any tokens to the build
/// and admits every worker.
pub struct JobSlots {
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    inner: Inner,
    #[cfg(windows)]
    slots: windows::Slots,
}

/// Below this, a link is over before capacity changes much, and a full
/// pool's thread starts cost more than gating its workers saves.
pub const SHORT_LINK_BYTES: u64 = 256 << 20;

/// Input bytes from which a Mach-O link alone on the machine gains from more
/// than one cache domain ([`JobSlots::place_macho`]).
#[cfg(target_os = "linux")]
const MACHO_DOMAIN_BYTES: u64 = 100 << 20;

/// Inputs the estimate samples before it stops.
const SAMPLED_INPUTS: usize = 64;

/// Whether a link's inputs are known or safely extrapolated to be below
/// [`SHORT_LINK_BYTES`]. A prefix sample scales to the whole list with a 4x
/// margin: one large input past it would only matter if the machine were
/// also busy when the link started.
pub fn is_short((priced, sampled, inputs): (Option<u64>, Option<u64>, usize)) -> bool {
    let bytes = match (priced, sampled) {
        (Some(priced), _) => priced,
        (None, Some(sampled)) if inputs <= SAMPLED_INPUTS => sampled,
        (None, Some(sampled)) => {
            let scaled = sampled.saturating_mul(inputs as u64) / SAMPLED_INPUTS as u64;
            scaled.saturating_mul(4)
        }
        (None, None) => return false,
    };
    bytes < SHORT_LINK_BYTES
}

/// At or above this, a link skips the build-first delay for freed tokens.
pub const GIANT_LINK_BYTES: u64 = 1 << 30;

/// Whether a link's inputs are known or estimated to reach
/// [`GIANT_LINK_BYTES`] (a prefix sample scaled to the whole list).
pub fn is_giant((priced, sampled, inputs): (Option<u64>, Option<u64>, usize)) -> bool {
    let bytes = match (priced, sampled) {
        (Some(priced), _) => priced,
        (None, Some(sampled)) => sampled.saturating_mul(inputs.max(1) as u64) / inputs.clamp(1, SAMPLED_INPUTS) as u64,
        (None, None) => return false,
    };
    bytes >= GIANT_LINK_BYTES
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
enum Inner {
    Build(bald_jobserver_unix::Slots),
    #[cfg(target_os = "linux")]
    Load(load::LoadSlots),
}

/// Several automatically sized ELF links sharing a hybrid host. Count
/// links before pricing, while each might still start a full set of
/// helpers for a pool that ends up using just one or two of them.
#[cfg(target_os = "linux")]
pub struct HybridBatch {
    links: usize,
}

#[cfg(target_os = "linux")]
impl HybridBatch {
    /// Small groups still leave room for speculative workers.
    pub fn current() -> Option<Self> {
        Self::with_peers(bald_exiting::other_links())
    }

    fn with_peers(others: usize) -> Option<Self> {
        (others >= 4).then_some(Self { links: others.saturating_add(1) })
    }

    // A link can outlast its neighbors. Give it room to finish as they
    // leave, even when the build started dozens of links together.
    const BYTES_PER_WORKER: u64 = 24 << 20;

    // Thousands of tiny objects can take longer than much larger
    // archives. Avoid both the cap and an extra pass over long lists.
    const MAX_INPUTS: usize = 512;

    fn can_share(sizes: (Option<u64>, Option<u64>, usize)) -> bool {
        sizes.2 <= Self::MAX_INPUTS && is_short(sizes)
    }

    /// A startup load sample can show every short link the same idle
    /// CPUs. Use this share only for an automatic pool,
    /// outside a jobserver and on the whole performance CPU set.
    pub fn limit_workers(
        self,
        sizes: (Option<u64>, Option<u64>, usize),
        slots: Option<&JobSlots>,
        price_all: impl FnOnce() -> u64,
        file_bytes: impl FnOnce(u64) -> u64,
    ) {
        if slots.is_none()
            && Self::can_share(sizes)
            && bald_cache_placement::confined().is_none()
            && let Some(cpus) = bald_pool_topology::unrestricted_performance_cpus()
            // The sampled prefix can miss a long tail of large archives.
            && let Some(workers) = self.share(cpus.get(), sizes.0.unwrap_or_else(price_all), file_bytes)
        {
            bald_execution::cap_workers(workers);
        }
    }

    fn share(self, cpus: usize, bytes: u64, file_bytes: impl FnOnce(u64) -> u64) -> Option<usize> {
        if bytes >= SHORT_LINK_BYTES {
            return None;
        }
        // A search has a nominal cost even if no library member is
        // extracted. A link with as many bytes in files can still be
        // applying relocations when its neighbors have finished.
        let files = file_bytes(bytes);
        let floor = bytes.div_ceil(Self::BYTES_PER_WORKER) as usize;
        let floor = floor.max(files.div_ceil(4 << 20) as usize);
        let workers = (cpus / self.links).max(floor).max(1);
        (workers < cpus).then_some(workers)
    }
}

#[cfg(all(test, target_os = "linux"))]
#[test]
fn competing_hybrid_links_share_the_fast_cores() {
    for others in 0..4 {
        assert!(HybridBatch::with_peers(others).is_none());
    }
    let count = HybridBatch::MAX_INPUTS;
    assert!(HybridBatch::can_share((Some(1), None, count)));
    assert!(HybridBatch::can_share((None, Some(1), count)));
    assert!(!HybridBatch::can_share((Some(1), None, count + 1)));
    assert!(!HybridBatch::can_share((None, Some(1), count + 1)));
    assert!(!HybridBatch::can_share((Some(SHORT_LINK_BYTES), None, count)));
    let files = |cpus, size| HybridBatch::with_peers(7).unwrap().share(cpus, size, |bytes| bytes);
    assert_eq!(files(16, 8 << 20), Some(2));
    assert_eq!(files(16, (8 << 20) + 1), Some(3));
    assert_eq!(files(2, 8 << 20), None);
    let share = |others, cpus, bytes| HybridBatch::with_peers(others).unwrap().share(cpus, bytes, |_| 0);
    let unit = HybridBatch::BYTES_PER_WORKER;
    assert_eq!(share(4, 16, unit), Some(3));
    assert_eq!(share(7, 16, unit), Some(2));
    assert_eq!(share(7, 8, unit), Some(1));
    assert_eq!(share(31, 16, 0), Some(1));
    assert_eq!(share(usize::MAX, 32, unit), Some(1));
    assert_eq!(share(7, 16, unit * 2 + 1), Some(3));
    assert_eq!(share(7, 16, SHORT_LINK_BYTES), None);
    assert_eq!(share(4, 16, u64::MAX), None);
}

impl JobSlots {
    /// Gate this process's later worker pools on the inherited jobserver, or
    /// on idle CPUs. None when neither is available; sizing is then unchanged.
    /// A short link (see [`is_short`]) also creates its pools no wider than
    /// the capacity it sees then. `sizes` is (all inputs' bytes if priced,
    /// the sampled prefix's bytes, the input count).
    pub fn join_build(sizes: (Option<u64>, Option<u64>, usize)) -> Option<Self> {
        #[cfg(target_os = "linux")]
        {
            let short = is_short(sizes);
            bald_exiting::register_linking();
            if short {
                Self::reconsider_placement();
            }
            // A giant link is usually the build's last step, which nothing
            // else can overlap: it does not wait behind queued jobs.
            let inner = match bald_jobserver_unix::Slots::join_build(!is_giant(sizes)) {
                Some(slots) => Inner::Build(slots),
                // A short link reads the load once: no sampler, no gate. One
                // confined to its cache domain keeps the domain's width: the
                // machine-wide load is mostly other domains'.
                None if short => {
                    let idle = load::idle_cpus()?;
                    // Confined: at least half the domain's cores, whatever
                    // the machine-wide load (mostly other domains') says.
                    let floor = bald_cache_placement::confined().map_or(0, |cores| cores / 2);
                    // Beside other programs' work, and no other link, the
                    // share a scheduler gives a full pool: ripgrep debug
                    // beside a busy loop per CPU took 255 ms on one worker,
                    // 118 on eight, and LLD 165. A build's concurrent links
                    // keep to the idle CPUs: 96 of Firedancer's at once
                    // ran best on one worker each.
                    let share = load::fair_share_now().filter(|_| bald_exiting::other_links() == 0).unwrap_or(0);
                    bald_execution::cap_workers((1 + idle).max(floor).max(share));
                    return None;
                }
                None => Inner::Load(load::LoadSlots::start()?),
            };
            if short {
                bald_execution::size_pools_to_capacity();
            }
            Some(Self { inner })
        }
        // Cargo hands rustc, and so the linker, a semaphore jobserver. Without
        // one, Windows sizing is unchanged: it has no load average to read.
        #[cfg(windows)]
        {
            let mut slots = windows::Slots::join_build(!is_giant(sizes))?;
            let short = is_short(sizes);
            // No token free as the link starts: the build has every CPU.
            // Beside 16 rustc jobs (ruff's tests at -j16 on a Ryzen 7700X),
            // a link's large pages and its idle workers slowed the compilers
            // more than they sped the link: rustc took 291 G cycles beside
            // Bald, 243 G with one worker and ordinary pages (LLD: 207 G),
            // and the build 21.96 s against 21.38 (medians of 5). A short link
            // stays narrow; a longer one still widens as the build frees tokens.
            if slots.saturated() {
                bald_alloc_pages::prefer_ordinary_pages();
                if short {
                    bald_execution::cap_workers(1);
                }
                // Nor are helpers lowered (the type merge's, the GUID's, the
                // early map's): with no CPU idle, a below-normal thread waits
                // for the scheduler's starvation boost, seconds, and the link
                // waiting on it idles. In ruff's test-edit loop lean links
                // stalled 24 s of 123 s so, beside 0.4 s of 52 s for the rest.
                bald_execution::raise_lowered_threads();
                slots.lean = true;
            }
            if short {
                bald_execution::size_pools_to_capacity();
            }
            Some(Self { slots })
        }
        // No idle-CPU budget without a jobserver: macOS has no cheap count
        // of runnable tasks (summing proc_pidinfo's running threads over the
        // user's processes takes 0.4-0.9 ms), and on a 10-core M4 ten
        // concurrent links at --threads=1 were only 2-5% faster than at
        // their default width.
        #[cfg(target_os = "macos")]
        {
            let short = is_short(sizes);
            let inner = Inner::Build(bald_jobserver_unix::Slots::join_build(!is_giant(sizes))?);
            if short {
                bald_execution::size_pools_to_capacity();
            }
            Some(Self { inner })
        }
        #[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
        {
            let _ = sizes;
            None
        }
    }

    /// Note the load as a link starts, while its process still runs one
    /// thread: the short-link width check discounts what later helpers
    /// leave behind.
    pub fn note_start() {
        #[cfg(target_os = "linux")]
        load::note_start();
    }

    /// Keep a short link on the cores of its local last-level cache domain
    /// (see `bald_cache_placement`). Call as early as the sizes are known,
    /// before the link reads much or starts threads.
    /// Only for an automatically sized one-shot link (`automatic`).
    pub fn place(automatic: bool, sizes: (Option<u64>, Option<u64>, usize)) {
        if !automatic || !is_short(sizes) {
            return;
        }
        if let Some(cores) = bald_cache_placement::confine_to_local_cache() {
            bald_execution::cap_workers(cores);
        }
    }

    /// [`Self::place`] for a one-shot Mach-O link, whose inputs' total size
    /// `bytes` tells. Mach-O links work more per input byte than ELF links
    /// (folding, hashing, thunks), in many short parallel phases. Alone on
    /// 96 CPUs, Clang (215 MB of inputs) linked in 168 ms on every domain,
    /// 253 on one; ripgrep (98 MB) as fast on one. And workers that search
    /// longer before they sleep linked Typst on 16 workers in 77 ms, not 94.
    /// Beside other links both cost time: 16 of rust-analyzer's at once took
    /// 320 ms, not 254.
    pub fn place_macho(automatic: bool, sizes: (Option<u64>, Option<u64>, usize), bytes: impl FnOnce() -> u64) {
        #[cfg(target_os = "linux")]
        {
            // Before looking for others, so that links that start together
            // see each other.
            bald_exiting::register_linking();
            let one_domain = automatic && is_short(sizes) && bytes() < MACHO_DOMAIN_BYTES;
            if one_domain || bald_exiting::other_links() != 0 || !load::mostly_idle() {
                return Self::place(automatic, sizes);
            }
            rayon::set_patient_idle_search(true);
        }
        #[cfg(not(target_os = "linux"))]
        {
            let _ = bytes;
            Self::place(automatic, sizes);
        }
    }

    /// A confined short link that has since waited for a CPU (a tenth as
    /// long as it ran) is on a saturated machine: its domain is crowded.
    /// Undo the placement and take one worker, like `--threads=1`, so the
    /// scheduler can balance it. Call before its pools exist. With 96
    /// Firedancer links at once, confined links took 63 ms each (median)
    /// against 33 ms for unpinned single-worker links.
    #[cfg(target_os = "linux")]
    fn reconsider_placement() {
        if load::contended() == Some(true) && bald_cache_placement::unconfine() {
            bald_execution::cap_workers(1);
        }
    }

    /// Give the build its tokens back and admit every worker, before the
    /// link's completion releases the recipe. Reports them under `--stats`.
    pub fn release(slots: Option<Self>, stats: bool) {
        if let Some(slots) = slots.filter(|_| stats) {
            #[cfg(windows)]
            if slots.slots.lean {
                let _ = writeln!(
                    std::io::stderr(),
                    "bald: jobserver: {} jobs, none free at start: ordinary pages",
                    slots.slots.limit
                );
            }
            let _ = writeln!(std::io::stderr(), "bald: jobserver: held {} tokens", slots.held());
        }
    }

    /// Most tokens held at once (jobserver), or the current budget (load).
    pub fn held(&self) -> usize {
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            match &self.inner {
                Inner::Build(slots) => slots.held(),
                #[cfg(target_os = "linux")]
                Inner::Load(slots) => slots.held(),
            }
        }
        #[cfg(windows)]
        {
            self.slots.held()
        }
        #[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
        {
            0
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{SHORT_LINK_BYTES, is_short};

    #[test]
    fn short_links_need_known_or_safely_scaled_sizes() {
        const MIB: u64 = 1 << 20;
        assert!(is_short((Some(SHORT_LINK_BYTES - 1), None, 1000)));
        assert!(!is_short((Some(SHORT_LINK_BYTES), Some(MIB), 10)));
        assert!(is_short((None, Some(100 * MIB), 64)));
        // 244 inputs, 3.4 MiB in the first 64: about 13 MiB, 52 with margin.
        assert!(is_short((None, Some(3 * MIB + MIB / 2), 244)));
        // 2,000 inputs with 15 MiB sampled: 469 MiB scaled.
        assert!(!is_short((None, Some(15 * MIB), 2000)));
        assert!(!is_short((None, None, 3)));
    }
}
