//! Parallel jobs of one correctness campaign, and finding identities.
use std::fmt::Display;
use std::io::{Read, Seek};
use std::process::Command;

/// The exit status of a campaign that could check nothing here, as Automake
/// spells it: neither a pass nor a finding.
pub const NOTHING_CHECKED: u8 = 77;

/// `nothing_checked` as an error, for a campaign to end with.
#[derive(Debug)]
pub struct NothingChecked(pub String);
impl Display for NothingChecked {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}
impl std::error::Error for NothingChecked {}

/// End a campaign that `reason` (a missing tool, another host) keeps from
/// running any case.
pub fn nothing_checked(reason: impl Display) -> ! {
    println!("skipping: {reason}");
    std::process::exit(NOTHING_CHECKED.into())
}

/// Seeds of job `job`: job 0 keeps the campaign's seed, so `--jobs 1` and
/// a job's reported seed both replay. Sequential campaigns use `seed + index`
/// and stay far below a billion cases, so the jobs never overlap.
pub fn job_seed(seed: u64, job: usize) -> u64 {
    seed.wrapping_add(job as u64 * 1_000_000_000)
}

/// How a set of jobs ended.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Verdict {
    pub clean: usize,
    /// Jobs that exited 1: they reported findings.
    pub found: usize,
    /// Jobs that exited 77: no case could run on this host.
    pub idle: usize,
    /// Jobs that failed any other way: harness errors.
    pub broken: usize,
}

/// Run `jobs` copies of `program`, each as `program SECONDS SEED FLAGS...` on
/// its own [`job_seed`], and print each one's output, prefixed, in job order.
pub fn run(
    program: &std::path::Path,
    seconds: f64,
    seed: u64,
    flags: &[String],
    jobs: usize,
) -> std::io::Result<Verdict> {
    let children = (0..jobs)
        .map(|job| {
            let mut cmd = Command::new(program);
            cmd.arg(seconds.to_string()).arg(job_seed(seed, job).to_string()).args(flags);
            let log = tempfile::tempfile()?;
            cmd.stdout(log.try_clone()?).stderr(log.try_clone()?);
            Ok((job, cmd.spawn()?, log))
        })
        .collect::<std::io::Result<Vec<_>>>()?;
    let mut verdict = Verdict::default();
    for (job, mut child, mut log) in children {
        let status = child.wait()?;
        let mut text = String::new();
        log.rewind()?;
        log.read_to_string(&mut text)?;
        for line in text.lines() {
            println!("[job {job}, seed {}] {line}", job_seed(seed, job));
        }
        match status.code() {
            Some(0) => verdict.clean += 1,
            Some(1) => verdict.found += 1,
            Some(code) if code == NOTHING_CHECKED.into() => verdict.idle += 1,
            _ => verdict.broken += 1,
        }
    }
    Ok(verdict)
}

/// A finding's identity across cases: its first line without numbers, so
/// seeds, addresses and indices do not make one divergence many.
pub fn signature(message: &str) -> String {
    let line = message.lines().next().unwrap_or_default();
    let mut signature = String::with_capacity(line.len());
    for c in line.chars() {
        if c.is_ascii_digit() {
            if !signature.ends_with('N') {
                signature.push('N');
            }
        } else {
            signature.push(c);
        }
    }
    signature
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn jobs_keep_the_first_seed_and_never_overlap() {
        assert_eq!(job_seed(17, 0), 17);
        assert_eq!(job_seed(17, 2), 2_000_000_017);
        assert_eq!(job_seed(u64::MAX, 1), 999_999_999);
    }

    #[test]
    fn signatures_ignore_numbers_and_later_lines() {
        assert_eq!(signature("divergence at 0x1003, case 12\ndetail 7"), signature("divergence at 0x2, case 9"));
        assert_ne!(signature("divergence at 1"), signature("another divergence"));
    }

    #[cfg(unix)]
    #[test]
    fn verdicts_count_findings_and_harness_errors() {
        use std::os::unix::fs::PermissionsExt;
        // Each job exits with its seed's billions, except that job 3 exits 77.
        let dir = tempfile::tempdir().unwrap();
        let program = dir.path().join("campaign");
        std::fs::write(&program, "#!/bin/sh\njob=$(( $2 / 1000000000 ))\n[ $job != 3 ] || job=77\nexit $job\n")
            .unwrap();
        std::fs::set_permissions(&program, std::fs::Permissions::from_mode(0o755)).unwrap();
        let verdict = run(&program, 1.0, 0, &[], 4).unwrap();
        assert_eq!(verdict, Verdict { clean: 1, found: 1, idle: 1, broken: 1 });
    }
}
