//! CLI and isolated work directories shared by the seeded probe harnesses.
use anyhow::{Context, Result, bail, ensure};
use bald_test_support_fuzz::{root, symlink, which};
use bald_test_support_fuzz_jobs::nothing_checked;
use std::{
    env, fs,
    path::{Path, PathBuf},
    time::{Instant, SystemTime, UNIX_EPOCH},
};

#[derive(Default)]
pub struct Options {
    pub first: u64,
    pub work: PathBuf,
    pub bald: PathBuf,
    pub arch: String,
    pub drivers: Vec<String>,
    pub reduce: Option<PathBuf>,
    pub symbol: Option<String>,
    pub strict: bool,
    budget: Option<f64>,
    count: u64,
}

impl Options {
    pub fn parse(architectures: &[&str], exact: bool, tools: &[&str]) -> Result<Self> {
        let mut args = env::args().skip(1);
        let mut o = Self {
            first: (SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos() & 0xfffff) as u64,
            work: env::temp_dir().join(if exact { "bald-fuzz-script-exact" } else { "bald-fuzz-probes" }),
            arch: architectures.first().unwrap_or(&"").to_string(),
            drivers: vec!["gnu".into(), "lld".into()],
            ..Default::default()
        };
        let mut count = None;
        let mut positional = vec![];
        while let Some(flag) = args.next() {
            let (key, value) = flag.split_once('=').map_or((flag.as_str(), None), |(a, b)| (a, Some(b)));
            let mut next = || {
                value.map(str::to_owned).or_else(|| args.next()).with_context(|| format!("missing argument for {key}"))
            };
            match key {
                "--work" => o.work = next()?.into(),
                "--bald" => o.bald = next()?.into(),
                "--seed" => o.first = next()?.parse()?,
                "--seeds" => count = Some(next()?.parse()?),
                "--arch" if !architectures.is_empty() => {
                    o.arch = next()?;
                    ensure!(architectures.contains(&o.arch.as_str()), "unknown architecture {}", o.arch);
                }
                "--driver" if exact => {
                    o.drivers = next()?.split(',').map(str::to_owned).collect();
                    ensure!(o.drivers.iter().all(|d| d == "lld" || d == "gnu"), "expected gnu or lld");
                }
                "--strict" if exact => o.strict = true,
                "--reduce" if exact => o.reduce = Some(next()?.into()),
                "--symbol" if exact => o.symbol = Some(next()?),
                "-h" | "--help" => {
                    println!(
                        "{} [seconds] [seed] [--bald PATH] [--seed N] [--seeds N] [--work DIR]",
                        env!("CARGO_BIN_NAME")
                    );
                    if exact {
                        println!("[--driver gnu,lld] [--strict] [--reduce DIR --symbol NAME]");
                    }
                    if !architectures.is_empty() {
                        println!("[--arch {}]", architectures.join("|"));
                    }
                    std::process::exit(0);
                }
                flag if flag.starts_with('-') => bail!("unexpected option {flag}"),
                _ => positional.push(flag),
            }
        }
        ensure!(positional.len() <= 2, "expected [seconds] [seed]");
        if let Some(s) = positional.first() {
            let secs: f64 = s.parse()?;
            ensure!(secs.is_finite() && secs >= 0.0, "invalid budget");
            o.budget = (secs > 0.0).then_some(secs);
        }
        if let Some(s) = positional.get(1) {
            o.first = s.parse()?;
        }
        o.count = count.unwrap_or(if o.budget.is_some() {
            1 << 30
        } else if exact {
            100
        } else {
            50
        });
        let missing = tools.iter().copied().filter(|t| which(t).is_none()).collect::<Vec<_>>();
        if !missing.is_empty() {
            nothing_checked(format!("{} not found", missing.join(", ")));
        }
        if o.bald.as_os_str().is_empty() {
            o.bald = ["ci-test", "release", "debug"]
                .into_iter()
                .map(|profile| root().join("target").join(profile).join("bald"))
                .find(|p| p.is_file())
                .context("build bald or pass --bald PATH")?;
        }
        o.bald = o.bald.canonicalize().with_context(|| format!("cannot resolve {}", o.bald.display()))?;
        o.work = std::path::absolute(&o.work)?;
        Ok(o)
    }
    pub fn seeds(&self) -> impl Iterator<Item = u64> + '_ {
        let start = Instant::now();
        (0..self.count).map_while(move |i| {
            if self.budget.is_some_and(|s| start.elapsed().as_secs_f64() > s) {
                None
            } else {
                self.first.checked_add(i)
            }
        })
    }
    pub fn drivers(&self, dir: &Path, names: &[&str]) -> Result<()> {
        for name in names {
            let path = dir.join(name);
            if !path.exists() {
                symlink(&self.bald, &path)?;
            }
        }
        Ok(())
    }
    pub fn case(&self, name: &str, names: &[&str]) -> Result<PathBuf> {
        fs::create_dir_all(&self.work)?;
        let dir = self.work.join(name);
        // A rerun must not erase a previously retained disagreement.
        let dir = match fs::create_dir(&dir) {
            Ok(()) => dir,
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                tempfile::Builder::new().prefix(&format!("{name}-")).tempdir_in(&self.work)?.keep()
            }
            Err(e) => return Err(e.into()),
        };
        self.drivers(&dir, names)?;
        Ok(dir)
    }
}

#[cfg(test)]
pub fn hex(bytes: &[u8]) -> String {
    use std::fmt::Write;
    bytes.iter().fold(String::new(), |mut s, b| {
        write!(s, "{b:02x}").unwrap();
        s
    })
}
