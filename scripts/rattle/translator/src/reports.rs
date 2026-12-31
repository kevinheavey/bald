//! The latest link is only a discovery mechanism. Writers always use their
//! own directory, even if another invocation starts before they finish.
use crate::save_json;
use anyhow::{Context, Result};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    env, fs,
    os::unix::fs::symlink,
    path::{Path, PathBuf},
    process::Command,
};

pub(crate) fn digest_bytes(bytes: &[u8]) -> String {
    Sha256::digest(bytes).iter().map(|b| format!("{b:02x}")).collect()
}

pub(crate) fn digest(file: &Path) -> Result<String> {
    let mut hash = Sha256::new();
    use std::io::Read;
    let mut reader = fs::File::open(file)?;
    let mut buf = [0u8; 65536];
    loop {
        let n = reader.read(&mut buf)?;
        if n == 0 {
            break;
        }
        hash.update(&buf[..n]);
    }
    Ok(hash.finalize().iter().map(|b| format!("{b:02x}")).collect())
}

fn version(cmd: &mut Command) -> Option<String> {
    let out = cmd.output().ok()?;
    out.status.success().then(|| String::from_utf8_lossy(&out.stdout).trim().to_owned())
}

fn start(latest: &Path, meta: &Value) -> Result<PathBuf> {
    let parent = latest.parent().context("missing report parent")?;
    let runs = parent.join(".runs");
    fs::create_dir_all(&runs)?;
    let dir = tempfile::Builder::new().prefix("run-").tempdir_in(&runs)?;
    let id = dir.path().file_name().unwrap();
    let mut manifest = meta.clone();
    manifest["id"] = json!(id.to_string_lossy());
    manifest["status"] = json!("running");
    save_json(&dir.path().join("invocation.json"), &manifest)?;
    let link = dir.path().join("latest");
    symlink(Path::new(".runs").join(id), &link)?;
    // Serialize only migration and publication, never a build or probe.
    let lock = fs::File::open(&runs)?;
    lock.lock()?;
    if latest.is_dir() && !latest.is_symlink() {
        fs::rename(latest, dir.path().join("legacy"))?;
    }
    let path = dir.keep();
    fs::rename(path.join("latest"), latest)?;
    Ok(path)
}

fn finish(dir: &Path, result: Result<()>) -> Result<()> {
    let path = dir.join("invocation.json");
    let mut meta: Value = serde_json::from_slice(&fs::read(&path)?)?;
    let mut files = json!({});
    for name in [
        "cargo-units.json",
        "cargo-build.json",
        "coverage.json",
        "plan.json",
        "registry-tests.json",
        "report.json",
        "comparison.json",
        "probes.json",
        "exports.json",
        "summary.json",
    ]
    .into_iter()
    .chain(crate::probe::HELPER_REPORTS.iter().map(|&(_, file)| file))
    {
        let file = dir.join(name);
        if file.try_exists()? {
            files[name] = json!(digest(&file)?);
        }
    }
    meta["sha256"] = files;
    meta["status"] = json!(if result.is_ok() { "succeeded" } else { "failed" });
    save_json(&path, &meta)?;
    result
}

pub fn run(latest: &Path, work: impl FnOnce(&Path) -> Result<()>) -> Result<()> {
    let dir = start(latest, &json!({"args":env::args().skip(1).collect::<Vec<_>>()}))?;
    println!("Reports: {}", dir.display());
    finish(&dir, record_tools(&dir).and_then(|_| work(&dir)))
}

fn record_tools(dir: &Path) -> Result<()> {
    let path = dir.join("invocation.json");
    let mut meta: Value = serde_json::from_slice(&fs::read(&path)?)?;
    let tools = PathBuf::from(
        env::var_os("RATTLE_ROOT")
            .or_else(|| env::var_os("RATTLE_TOOLCHAIN"))
            .unwrap_or_else(|| "/workspace/rattle/rattle".into()),
    );
    let binary = tools.join("build/rattle");
    let compiler = binary.canonicalize().ok();
    let checkout = compiler.as_deref().and_then(|p| p.parent()?.parent()).unwrap_or(&tools);
    meta["tools"] = json!({
        "rustc":version(Command::new("rustc").arg("-Vv")),
        "cargo":version(Command::new("cargo").arg("-V")),
        "bald_revision":version(Command::new("git").arg("-C").arg(env!("CARGO_MANIFEST_DIR")).args(["rev-parse","HEAD"])),
        "translator_sha256":digest(&env::current_exe()?)?,
        "adapter_sha256":digest_bytes(crate::resolve::INSPECT),
        "reach_adapter_sha256":digest_bytes(crate::resolve::CAPTURE),
        "rattle":tools,
        "rattle_revision":version(Command::new("git").arg("-C").arg(checkout).args(["rev-parse","HEAD"])),
        "rattle_sha256":digest(&binary).ok()
    });
    for &(module, bytes) in crate::resolve::MODULES {
        meta["tools"][format!("{module}_sha256")] = json!(digest_bytes(bytes));
    }
    save_json(&path, &meta)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compiler_sources_match_the_embedded_modules() -> Result<()> {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("compiler");
        let mut expected = fs::read_dir(&root)?
            .map(|entry| entry.map(|e| e.path()))
            .collect::<std::io::Result<std::collections::BTreeSet<_>>>()?;
        expected.retain(|p| p.extension().is_some_and(|e| e == "rs"));
        for &(name, body) in crate::resolve::MODULES
            .iter()
            .chain(&[("resolve", crate::resolve::INSPECT), ("reach", crate::resolve::CAPTURE)])
        {
            let file = root.join(format!("{name}.rs"));
            assert!(expected.remove(&file), "duplicate or unknown compiler module {name}");
            assert_eq!(digest(&file)?, digest_bytes(body), "{name}");
        }
        assert!(expected.is_empty(), "missing compiler modules {expected:?}");
        Ok(())
    }

    #[test]
    fn every_helper_report_is_hashed() -> Result<()> {
        let root = tempfile::tempdir()?;
        let dir = start(&root.path().join("selection"), &json!({}))?;
        let mut keys = std::collections::BTreeSet::new();
        for &(key, file) in crate::probe::HELPER_REPORTS {
            assert!(keys.insert(key));
            assert!(!dir.join(file).exists());
            fs::write(dir.join(file), key)?;
        }
        finish(&dir, Ok(()))?;
        let manifest: Value = serde_json::from_slice(&fs::read(dir.join("invocation.json"))?)?;
        for &(key, file) in crate::probe::HELPER_REPORTS {
            assert_eq!(manifest["sha256"][file], digest_bytes(key.as_bytes()));
        }
        Ok(())
    }

    #[test]
    fn overlapping_failed_and_interrupted_reports() -> Result<()> {
        let root = tempfile::tempdir()?;
        let latest = root.path().join("selection");
        fs::create_dir(&latest)?;
        fs::write(latest.join("probes.json"), "stale")?;
        let begin = || start(&latest, &json!({}));
        let read = || -> Result<Value> { Ok(serde_json::from_slice(&fs::read(latest.join("invocation.json"))?)?) };
        let probe = begin()?;
        assert!(probe.join("legacy/probes.json").exists());
        fs::write(probe.join("probes.json"), "{}")?;
        let generate = begin()?;
        fs::write(generate.join("plan.json"), "{}")?;
        finish(&generate, Ok(()))?;
        finish(&probe, Ok(()))?;
        assert_eq!(latest.canonicalize()?, generate);
        assert_eq!(read()?["id"], generate.file_name().unwrap().to_str().unwrap());
        assert!(!latest.join("probes.json").exists());
        assert_eq!(read()?["sha256"]["plan.json"], digest(&generate.join("plan.json"))?);
        let failed = begin()?;
        assert!(finish(&failed, Err(anyhow::anyhow!("bad selection"))).is_err());
        assert_eq!(read()?["status"], "failed");
        assert!(!latest.join("plan.json").exists());
        let interrupted = begin()?;
        fs::write(interrupted.join("report.json"), "{}")?;
        assert_eq!(read()?["status"], "running");
        assert!(read()?["sha256"].is_null());
        Ok(())
    }
}
