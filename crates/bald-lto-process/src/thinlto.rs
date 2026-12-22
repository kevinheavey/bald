//! Size the LLVMgold backend in the isolated worker. Its CPU mask can be
//! wider than the one Bald has chosen for the linker's own worker pool.
use std::path::Path;

/// LLVMgold normally budgets one worker per physical core. On a hybrid
/// notebook using SMT for ThinLTO reduced both time and package joules
/// under sustained load. See clanker-docs/performance-notes.md.
pub fn worker_options(path: &str, mut options: Vec<String>) -> Vec<String> {
    if plain_thinlto(path, &options)
        && bald_env::jobserver_auth().is_none()
        // A CLI override can mask an invalid BALD_THREADS in the parent.
        && bald_env::link_workers(true, false, true).is_ok_and(|config| !config.configured())
        && let Some(jobs) = laptop_jobs()
    {
        options.push(format!("jobs={jobs}"));
    }
    options
}

// Allow ordinary code generation including the section policy Bald adds in
// LLD mode. Leave job counts, caches, saved stages and unknown options alone.
fn plain_thinlto(path: &str, options: &[String]) -> bool {
    Path::new(path).file_name().is_some_and(|name| name == "LLVMgold.so")
        && options.iter().any(|s| s == "thinlto")
        && options.iter().all(|s| {
            matches!(s.as_str(), "thinlto" | "O2" | "O3" | "-function-sections" | "-data-sections")
                || s.starts_with("mcpu=")
                || bald_lto_control::Control::parse(s) == Some(bald_lto_control::Control::SectionPolicy)
        })
}

fn laptop_jobs() -> Option<usize> {
    // Missing topology, restricted affinity or a smaller cgroup budget
    // leaves the choice to LLVM. Check the worker before it starts threads.
    if !bald_pool_topology::linux_hybrid_host() {
        return None;
    }
    let chassis = std::fs::read_to_string("/sys/class/dmi/id/chassis_type").ok()?;
    let smt = std::fs::read_to_string("/sys/devices/system/cpu/smt/active").ok()?;
    let online = std::fs::read_to_string("/sys/devices/system/cpu/online").ok()?;
    let available = std::thread::available_parallelism().ok()?.get();
    jobs(chassis.trim(), smt.trim(), online.trim(), available)
}

fn jobs(chassis: &str, smt: &str, online: &str, available: usize) -> Option<usize> {
    // SMBIOS Portable, Laptop, Notebook and Sub Notebook.
    (matches!(chassis, "8" | "9" | "10" | "14")
        && smt == "1"
        && (16..=32).contains(&available)
        && online == format!("0-{}", available - 1))
    .then_some(available)
}

#[cfg(test)]
mod tests {
    use super::{jobs, plain_thinlto};

    #[test]
    fn use_the_full_notebook_budget_only() {
        for (chassis, online, cpus) in [("10", "0-31", 32), ("9", "0-19", 20), ("14", "0-15", 16)] {
            assert_eq!(jobs(chassis, "1", online, cpus), Some(cpus));
        }
        for chassis in ["", "3", "7", "17", "23", "unknown"] {
            assert_eq!(jobs(chassis, "1", "0-31", 32), None);
        }
        assert_eq!(jobs("10", "0", "0-31", 32), None);
        assert_eq!(jobs("10", "1", "0-31", 16), None);
        assert_eq!(jobs("10", "1", "0-7,16-23", 16), None);
        assert_eq!(jobs("10", "1", "0-11", 12), None);
        assert_eq!(jobs("10", "1", "0-63", 64), None);
    }

    #[test]
    fn preserve_other_plugins_modes_and_user_options() {
        let gold = "/usr/lib/llvm-18/lib/LLVMgold.so";
        let mut options = vec!["mcpu=x86-64".to_owned(), "O2".to_owned()];
        assert!(!plain_thinlto(gold, &options));
        options.push("thinlto".to_owned());
        assert!(plain_thinlto(gold, &options));
        options.extend([
            "-function-sections".into(),
            "-data-sections".into(),
            bald_lto_control::Control::SectionPolicy.to_string(),
        ]);
        assert!(plain_thinlto(gold, &options));
        assert!(!plain_thinlto("liblto_plugin.so", &options));
        for other in [
            "jobs=1",
            "jobs=all",
            "jobs=0",
            "jobs=invalid",
            "cache-dir=/tmp",
            "thinlto-index-only",
            "save-temps",
            "emit-llvm",
            "lto-partitions=2",
        ] {
            options.push(other.to_owned());
            assert!(!plain_thinlto(gold, &options), "{other}");
            options.pop();
        }
    }
}
