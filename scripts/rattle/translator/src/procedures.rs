//! Host-only derive expansion. Use Cargo's actual proc-macro artifact and
//! rustc's own resolver. A macro name alone is never a rewrite rule.
use crate::{
    graph::{Graph, Package},
    reports::digest,
};
use anyhow::{Context, Result, ensure};
use serde::Serialize;
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::PathBuf,
    process::Command,
};

mod materialize;
#[cfg(test)]
mod tests;
pub use materialize::apply;

pub const PENDING: &str = "host proc macro pending";

#[derive(Debug, Clone, Serialize)]
pub struct Host {
    package_id: String,
    name: String,
    features: Value,
    #[serde(skip)]
    path: PathBuf,
    #[serde(skip)]
    artifact: PathBuf,
    #[serde(skip)]
    profile: Value,
    sha256: Option<String>,
}

impl Host {
    pub fn selected(unit: &Value) -> Result<Self> {
        ensure!(
            unit["mode"] == "build" && unit["target"]["kind"] == json!(["proc-macro"]),
            "unsupported procedural macro target"
        );
        Ok(Self {
            package_id: unit["pkg_id"].as_str().context("missing proc macro package")?.into(),
            name: unit["target"]["name"].as_str().context("missing proc macro name")?.into(),
            path: unit["target"]["src_path"].as_str().context("missing proc macro source")?.into(),
            features: unit["features"].clone(),
            profile: unit["profile"].clone(),
            artifact: PathBuf::new(),
            sha256: None,
        })
    }

    fn select(&mut self, artifacts: &BTreeMap<String, Vec<Value>>) -> Result<()> {
        let [msg] = artifacts.get(&self.package_id).map(Vec::as_slice).unwrap_or_default() else {
            anyhow::bail!("need one matching host proc macro artifact for {}", self.package_id)
        };
        ensure!(
            msg["target"]["src_path"] == json!(self.path)
                && msg["target"]["name"] == self.name
                && msg["target"]["kind"] == json!(["proc-macro"])
                && msg["profile"]["test"] == false
                && msg["features"] == self.features,
            "host target or features changed for {}",
            self.name
        );
        for key in ["opt_level", "debug_assertions", "overflow_checks"] {
            ensure!(
                !self.profile[key].is_null() && msg["profile"][key] == self.profile[key],
                "host profile mismatch for {}: {key}",
                self.name
            );
        }
        let files: Vec<PathBuf> = serde_json::from_value(msg["filenames"].clone())?;
        let [path] = files.as_slice() else { anyhow::bail!("ambiguous proc macro output") };
        let file = path.file_name().and_then(|n| n.to_str()).context("invalid host filename")?;
        ensure!(
            path.is_absolute()
                && !path.is_symlink()
                && path.is_file()
                && file.starts_with(&format!("lib{}-", self.name))
                && file.ends_with(".so"),
            "unexpected proc macro library for {}",
            self.name
        );
        self.sha256 = Some(digest(path)?);
        self.artifact = path.clone();
        Ok(())
    }

    fn verify(&self) -> Result<()> {
        ensure!(
            self.sha256.is_some() && !self.artifact.is_symlink() && Some(digest(&self.artifact)?) == self.sha256,
            "host proc macro changed for {}",
            self.name
        );
        Ok(())
    }
}

pub fn collect(graph: &mut Graph, tools: BTreeMap<String, Vec<Value>>, targets: &BTreeMap<String, Vec<Value>>) {
    for p in graph.values_mut() {
        if !p.blockers.remove(PENDING) {
            continue;
        }
        let check = || -> Result<()> {
            let mut matched =
                targets.get(&p.package_id).into_iter().flatten().filter(|m| {
                    m["target"]["src_path"] == json!(p.src.join("lib.rs")) && m["profile"]["test"] == p.test
                });
            let target = matched.next().context("missing proc macro consumer artifact")?;
            ensure!(
                matched.next().is_none()
                    && target["features"] == json!(p.features)
                    && target["target"]["kind"] == json!(["lib"]),
                "different proc macro consumer"
            );
            for key in ["opt_level", "debug_assertions", "overflow_checks"] {
                ensure!(
                    !p.profile[key].is_null() && p.profile[key] == target["profile"][key],
                    "different proc macro consumer profile: {key}"
                );
            }
            Ok(())
        };
        if let Err(e) = check().and_then(|_| p.procedures.values_mut().try_for_each(|tool| tool.select(&tools))) {
            p.blockers.insert(format!("host proc macro: {e:#}"));
        }
    }
}

pub fn tools<'a>(graph: &'a Graph, root: &'a Package) -> Result<BTreeMap<&'a str, &'a Host>> {
    let mut checked = BTreeSet::new();
    let mut pending = vec![root];
    let mut found = BTreeMap::new();
    while let Some(p) = pending.pop() {
        for tool in p.procedures.values() {
            if let Some(prev) = found.insert(tool.name.as_str(), tool) {
                ensure!(
                    prev.package_id == tool.package_id && prev.sha256 == tool.sha256,
                    "ambiguous host macro namespace {}",
                    tool.name
                );
            }
        }
        for dep in &p.deps {
            if checked.insert(dep) {
                pending.push(graph.get(dep).context("missing dependency in host tool lookup")?);
            }
        }
    }
    Ok(found)
}

pub fn attach(c: &mut Command, graph: &Graph, p: &Package, direct: bool) -> Result<()> {
    for tool in tools(graph, p)?.values() {
        tool.verify()?;
        c.arg("-L").arg(format!("dependency={}", tool.artifact.parent().unwrap().display()));
    }
    if direct {
        for (alias, tool) in &p.procedures {
            c.arg("--extern").arg(format!("{alias}={}", tool.artifact.display()));
        }
    }
    Ok(())
}
