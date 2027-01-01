//! A `rattle_exports` library has empty argument and environment vectors.
//! For a hosted executable redirect actual reads across the whole closure.
//! Standalone libraries and ordinary Rattle executables keep std::env.
use crate::{graph::Package, reports::digest_bytes, resolve::Resolver, standard::facade::Before, storage::at};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

pub(crate) const NAME: &str = "rt_inputs";
pub(crate) const MANIFEST: &str = "process-inputs.json";
pub(crate) const REFERENCE: &str =
    "pub use ::std::env::{Args,ArgsOs,Vars,VarsOs,args,args_os,vars,vars_os,var,var_os,temp_dir};\n";
const SOURCE: &str = include_str!("process_inputs/lib.rt");
const VECTORS: &str = include_str!("process_inputs/vectors.c");

fn library(root: &Path) -> Result<String> {
    crate::support::build(
        root,
        NAME,
        &[("src/lib.rt", SOURCE), ("vectors.c", VECTORS)],
        "    cc_deps = [\":vectors\"],\n",
        "load(\"@rules_cc//cc:cc_library.bzl\", \"cc_library\")\n",
        "cc_library(name = \"vectors\", srcs = [\"vectors.c\"])\n",
    )
}

type Sites = BTreeMap<PathBuf, BTreeMap<usize, (usize, String)>>;

fn inspect(src: &Path, records: &str, redirected: bool) -> Result<Sites> {
    let mut sites = Sites::new();
    let mut complete = false;
    for line in records.lines().filter(|l| l.starts_with("process-input")) {
        let fields: Vec<_> = line.split('\t').collect();
        match fields.as_slice() {
            ["process-input-complete"] if !complete => complete = true,
            ["process-input-block", loc, name] => bail!("unsupported hosted process input {name} at {loc}"),
            ["process-input", start, end, name, via] if !complete => {
                ensure!(
                    matches!(
                        *name,
                        "args"
                            | "args_os"
                            | "Args"
                            | "ArgsOs"
                            | "vars"
                            | "vars_os"
                            | "Vars"
                            | "VarsOs"
                            | "var"
                            | "var_os"
                            | "temp_dir"
                    ),
                    "unsupported hosted process operation {name} at {start}"
                );
                ensure!(via.parse::<bool>()? == redirected, "unexpected process input provider at {start}");
                let (path, lo) = at(src, start)?;
                let (file, hi) = at(src, end)?;
                ensure!(path == file && lo < hi, "invalid process input span at {start}");
                let site = (hi, (*name).to_owned());
                if let Some(earlier) = sites.entry(path).or_default().insert(lo, site.clone()) {
                    ensure!(site == earlier, "ambiguous process operation at {start}");
                }
            }
            _ => bail!("invalid process input inventory"),
        }
    }
    ensure!(complete, "incomplete process input inventory");
    Ok(sites)
}

fn counts(sites: &Sites) -> BTreeMap<&str, usize> {
    let mut result = BTreeMap::new();
    for (_, name) in sites.values().flat_map(|file| file.values()) {
        *result.entry(name.as_str()).or_default() += 1;
    }
    result
}

fn rewrite(src: &Path, mut sites: Sites, other: &Sites) -> Result<Vec<Value>> {
    for (file, more) in other {
        let revisions = sites.entry(file.clone()).or_default();
        for (pos, site) in more {
            if let Some(earlier) = revisions.insert(*pos, site.clone()) {
                ensure!(&earlier == site, "process input changes under cfg(test)");
            }
        }
    }
    let mut edits = Vec::new();
    for (file, sites) in sites {
        let mut text = fs::read_to_string(&file)?;
        let mut limit = text.len();
        for (lo, (hi, name)) in sites.into_iter().rev() {
            ensure!(hi <= limit, "overlapping process input edits");
            let before = text.get(lo..hi).context("invalid process input path")?;
            let path: syn::Path = syn::parse_str(before).context("process input requires a direct path")?;
            ensure!(
                !before.contains(['\n', '\r', '/']) && path.segments.iter().all(|s| s.arguments.is_none()),
                "multiline, generic or commented process input path"
            );
            let after = format!("::{NAME}::{name}");
            edits.push(json!({"file":file.strip_prefix(src)?,"byte":lo,"before":before,"after":after}));
            text.replace_range(lo..hi, &after);
            limit = lo;
        }
        syn::parse_file(&text)?;
        fs::write(file, text)?;
    }
    Ok(edits)
}

pub(crate) fn apply(
    root: &Path,
    src: &Path,
    id: &str,
    p: &Package,
    r: &Resolver<'_>,
    records: &str,
) -> Result<Option<(String, Value)>> {
    let found = inspect(src, records, false)?;
    if found.is_empty() {
        return Ok(None);
    }
    ensure!(
        !p.test && p.edition != "2015" && p.target_env.as_deref().is_none_or(|env| env == "gnu"),
        "process vectors require a hosted GNU executable with the extern prelude"
    );
    let inventory = |test, redirected| {
        let rows = if p.binaries.is_empty() { r.discover_mode(id, p, src, test)? } else { r.entry(id, p, src, test)? };
        inspect(src, &rows, redirected)
    };
    let other = inventory(true, false)?;
    let mut files = vec![];
    crate::specialize::files(src, &mut files)?;
    for file in files {
        ensure!(!fs::read_to_string(file)?.contains(NAME), "process input helper name collision");
    }
    let touched = found.keys().chain(other.keys()).cloned().collect();
    let before = Before::capture(touched, id, p, src, r)?;
    let edits = rewrite(src, found.clone(), &other)?;
    let label = library(root)?;
    let manifest = src.parent().context("missing hosted input package")?.join(MANIFEST);
    let support = json!({"library":label,"target":crate::graph::TARGET,
        "rust_facade_sha256":digest_bytes(REFERENCE.as_bytes()),"source_sha256":digest_bytes(SOURCE.as_bytes()),
        "vectors_sha256":digest_bytes(VECTORS.as_bytes())});
    crate::save_json(&manifest, &support)?;
    let (removed, hashes) = before.compare("hosted process inputs", id, p, src, r)?;
    for (test, sites) in [(false, &found), (true, &other)] {
        ensure!(counts(sites) == counts(&inventory(test, true)?), "changed process input inventory in test={test}");
    }
    Ok(Some((
        label,
        json!({"rule":"hosted process inputs","classification":"foreign","support":support,
        "sites":edits,"removed_imports":removed,"rust_mir_sha256":hashes,
        "normal":counts(&found),"tests":counts(&other),
        "limit":"GNU/Linux startup vectors must stay intact for the process lifetime. The native reader and Rattle implementation require runtime checks."}),
    )))
}
