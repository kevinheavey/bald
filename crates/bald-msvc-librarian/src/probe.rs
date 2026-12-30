//! Ask the selected LINK to do the library walk, without handing it
//! any user outputs, profile options or permission to force an image.
use super::{Discovery, Work, response};
use anyhow::{Context, Result, ensure};
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn request(arg: &str) -> bool {
    let Some(option) = arg.strip_prefix(['/', '-']) else { return !arg.starts_with('@') };
    let key = option.split(':').next().unwrap_or_default();
    matches!(
        key.to_ascii_lowercase().as_str(),
        "machine"
            | "dll"
            | "noentry"
            | "entry"
            | "subsystem"
            | "driver"
            | "def"
            | "export"
            | "alternatename"
            | "include"
            | "delayload"
            | "libpath"
            | "defaultlib"
            | "nodefaultlib"
            | "wholearchive"
            | "ignoreenv"
            | "inferasanlibs"
            | "guard"
            | "opt"
    )
}

pub(super) fn search(cmd: &Command, dir: &Path, stats: &mut Work) -> Result<Vec<u8>> {
    let scratch = tempfile::tempdir_in(dir)?;
    let path = scratch.path();
    let marker = format!("__bald_search_{}", path.file_name().unwrap().to_string_lossy());
    let mut probe = Command::new(cmd.get_program());
    for arg in cmd.get_args() {
        let arg = arg.to_str().context("non-Unicode LINK argument")?;
        if arg != "@inputs.rsp" && request(arg) {
            probe.arg(arg);
        }
    }
    // LINK resolves /include roots before LTCG and diagnoses the missing
    // one before generating code. Fail closed on a different tool protocol.
    probe
        .args(["/nologo", "/ltcg", "/incremental:no", "/manifest:no", "/verbose:lib"])
        .arg(format!("/include:{marker}"))
        .arg(format!("/out:{}", path.join("search.exe").display()))
        .arg(format!("/implib:{}", path.join("search.lib").display()));
    let rsp = path.join("inputs.rsp");
    fs::write(&rsp, response(probe.get_args())?)?;
    let mut invoke = Command::new(cmd.get_program());
    invoke.env_remove("LINK").env_remove("_LINK_").env("VSLANG", "1033").arg(format!("@{}", rsp.display()));
    if let Some(work) = cmd.get_current_dir() {
        invoke.current_dir(work).env_remove("LIB").arg("@inputs.rsp");
    }
    stats.searches += 1;
    let output = bald_process_lifetime::child::output(&mut invoke)?;
    let mut log = bald_c2_artifacts::link_log::normalize(output.stdout)?;
    log.extend(bald_c2_artifacts::link_log::normalize(output.stderr)?);
    #[cfg(unix)]
    super::normalize_wine_search(&mut log)?;
    ensure!(
        !output.status.success()
            && log.split(|&b| b == b'\n').any(|line| {
                line.windows(marker.len()).any(|s| s == marker.as_bytes()) && line.windows(7).any(|s| s == b"LNK2001")
            })
            && !path.join("search.exe").exists(),
        "MSVC library discovery failed: {}",
        String::from_utf8_lossy(&log)
    );
    Ok(log)
}

fn libraries(log: &[u8]) -> Result<Vec<PathBuf>> {
    let mut paths = BTreeSet::new();
    for line in log.split(|&b| b == b'\n') {
        let Some(file) = line.trim_ascii().strip_prefix(b"Searching ").and_then(|s| s.strip_suffix(b":")) else {
            continue;
        };
        if file.last_chunk::<4>().is_some_and(|e| e.eq_ignore_ascii_case(b".lib")) {
            let file = PathBuf::from(std::str::from_utf8(file)?);
            #[cfg(unix)]
            let file = if file.as_os_str().as_encoded_bytes().get(1) == Some(&b':') {
                bald_c2_artifacts::wine::Drives::current().host(&file).context("unmapped Wine library path")?
            } else {
                file
            };
            paths.insert(file);
        }
    }
    Ok(paths.into_iter().filter(|p| p.is_file()).collect())
}

pub(super) fn discover(
    cmd: &mut Command,
    log: &[u8],
    discovery: &mut Discovery,
    optional: &[String],
    globs: &[String],
) -> Result<bool> {
    if globs.is_empty() && optional.iter().all(|name| discovery.known.contains(name)) {
        return Ok(false);
    }
    discovery.extend(cmd, libraries(log)?, optional, globs)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn discovery_only_forwards_selection_inputs() {
        for arg in [
            "@foreign.rsp",
            "/GENPROFILE",
            "-useprofile",
            "/ltcg:pgi",
            "/Force:unresolved",
            "/PGD:x",
            "/out:y",
            "/pdb:z",
            "/linkrepro:test",
            "/map",
            "/ltcgout:x",
            "/implib:a",
        ] {
            assert!(!request(arg), "{arg}");
        }
        for arg in
            ["test.obj", r"C:\files\a.lib", "-libpath:libs", "/NODEFAULTLIB:a", "/include:foo", "/WHOLEARCHIVE:b.lib"]
        {
            assert!(request(arg), "{arg}");
        }
    }
}
