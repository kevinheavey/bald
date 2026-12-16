//! Whether an output's writes land on a machine that is already busy
//! writing or running: then pages a link need not store cost more than
//! the faults they save.
//!
//! An `--incremental` link leaves room after its debug sections for
//! patches to grow into. Prepared ahead (reserved, its pages written as
//! zeros) the room costs nothing on the write's critical path, and a large
//! link alone is fastest so: left a hole, x86-64 mold's debug link took up
//! to 40% longer. But the zeros are stored. Cargo links a workspace's test
//! binaries at once, and nushell's 64 then waited on writeback: their clean
//! build took twice as long as with the room left a hole.

/// Whether the dirty pages waiting to be written already reach half the
/// kernel's background writeback threshold, or other runnable tasks fill
/// this process's CPUs. Unknown counts as quiet.
pub fn heavy() -> bool {
    let read = |path: &str| std::fs::read_to_string(path).ok();
    let sysctl = |name: &str| read(&format!("/proc/sys/vm/{name}")).and_then(|text| text.trim().parse().ok());
    let background = (sysctl("dirty_background_bytes"), sysctl("dirty_background_ratio"));
    read("/proc/meminfo").is_some_and(|meminfo| backlog(&meminfo, background))
        || read("/proc/loadavg").is_some_and(|loadavg| crowded(&loadavg, bald_pool_topology::usable_cpus()))
}

/// Dirty and in-flight pages (`/proc/meminfo`) at least half the
/// background threshold: `dirty_background_bytes`, or else
/// `dirty_background_ratio` percent of available memory.
fn backlog(meminfo: &str, (bytes, ratio): (Option<u64>, Option<u64>)) -> bool {
    let field = |key: &str| -> Option<u64> {
        let line = meminfo.lines().find_map(|line| line.strip_prefix(key)?.strip_prefix(':'))?;
        line.split_whitespace().next()?.parse::<u64>().ok()?.checked_mul(1024)
    };
    let (Some(dirty), Some(writeback), Some(available)) = (field("Dirty"), field("Writeback"), field("MemAvailable"))
    else {
        return false;
    };
    let threshold = match bytes {
        Some(bytes) if bytes != 0 => bytes,
        _ => available / 100 * ratio.unwrap_or(10),
    };
    dirty + writeback >= threshold / 2
}

/// More tasks runnable host-wide (`/proc/loadavg`'s fourth field) than
/// `cpus` and this link: other links, compilers and tests besides it.
fn crowded(loadavg: &str, cpus: std::num::NonZeroUsize) -> bool {
    let running = loadavg.split_whitespace().nth(3).and_then(|field| field.split_once('/')?.0.parse::<usize>().ok());
    running.is_some_and(|running| running > cpus.get().saturating_add(1))
}

#[cfg(test)]
mod tests {
    use super::{backlog, crowded};

    fn meminfo(dirty_kib: u64, writeback_kib: u64, available_kib: u64) -> String {
        format!(
            "MemTotal: 1 kB\nMemAvailable: {available_kib} kB\nDirty: {dirty_kib} kB\nWriteback: {writeback_kib} kB\n"
        )
    }

    #[test]
    fn a_backlog_is_half_the_background_threshold() {
        // 10% of 16 GiB available is 1.6 GiB: half is 0.8 GiB.
        let available = 16 << 20;
        assert!(!backlog(&meminfo(700 << 10, 0, available), (Some(0), Some(10))));
        assert!(backlog(&meminfo(600 << 10, 300 << 10, available), (Some(0), Some(10))));
        // An explicit byte threshold wins over the ratio.
        assert!(backlog(&meminfo(64 << 10, 0, available), (Some(100 << 20), Some(10))));
        assert!(!backlog(&meminfo(64 << 10, 0, available), (None, Some(10))));
        // Unreadable counts as quiet.
        assert!(!backlog("MemTotal: 1 kB\n", (None, None)));
    }

    #[test]
    fn crowded_is_more_runnable_than_cpus_and_this_link() {
        let cpus = std::num::NonZeroUsize::new(8).unwrap();
        assert!(!crowded("0.50 0.40 0.30 9/1234 5678\n", cpus));
        assert!(crowded("0.50 0.40 0.30 10/1234 5678\n", cpus));
        assert!(!crowded("garbage", cpus));
    }
}
