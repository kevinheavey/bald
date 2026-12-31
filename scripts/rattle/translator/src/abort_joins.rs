//! Rattle's Rust dialect gives join() the error type Infallible because
//! the process aborts on a panic. Preserve Rust's unwind path verbatim
//! except for an identity conversion on the original boxed payload.
use crate::{graph::Package, reports::digest_bytes, resolve::Resolver};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

mod mixed;

pub(super) fn candidate(rows: &str) -> bool {
    rows.lines().any(|row| row.starts_with("abort_join\t")) || mixed::candidate(rows)
}

const MODULE: &str = "__rattle_threads";
const HELPER: &str = include_str!("abort_joins/payload.rs");
type Sites = BTreeMap<PathBuf, BTreeMap<usize, (usize, String)>>;

fn inventory(src: &Path, records: &str) -> Result<Sites> {
    let mut sites = Sites::new();
    for row in records.lines().filter_map(|record| record.strip_prefix("abort_join\t")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        let [kind @ ("scoped" | "unscoped"), start, end] = fields.as_slice() else {
            bail!("unknown thread join evidence")
        };
        let (file, lo) = start.rsplit_once(':').context("missing payload start")?;
        let (other, hi) = end.rsplit_once(':').context("missing payload end")?;
        let file = Path::new(file);
        ensure!(
            file == Path::new(other) && file.canonicalize()?.starts_with(src.canonicalize()?),
            "join outside staged file"
        );
        let path = file.strip_prefix(src)?.to_owned();
        let old = sites.entry(path).or_default().insert(lo.parse()?, (hi.parse()?, kind.to_string()));
        ensure!(old.is_none(), "ambiguous or repeated join at {start}");
    }
    Ok(sites)
}

pub(super) fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<Value> {
    let check = || -> Result<_> { Ok([r.abort_joins(id, p, src, false)?, r.abort_joins(id, p, src, true)?]) };
    let mut rows = check()?;
    ensure!(candidate(&rows[0]) || candidate(&rows[1]), "no direct std thread join forwarding to resume_unwind");
    let mut files = vec![];
    crate::specialize::files(src, &mut files)?;
    for file in files {
        ensure!(!fs::read_to_string(&file)?.contains(MODULE), "thread helper collision in {}", file.display());
    }
    for ext in ["", ".rs", ".rt"] {
        ensure!(!src.join(format!("{MODULE}{ext}")).try_exists()?, "thread helper path collision");
    }

    let mut merged = mixed::prepare(src, id, p, r, &rows)?;
    if merged.is_some() {
        rows = check()?;
    }
    let mut plan = inventory(src, &rows[0])?;
    ensure!(plan == inventory(src, &rows[1])?, "panic forwarding sites differ in test mode");
    if let Some(proof) = &merged {
        proof.add_calls(src, &rows, &mut plan)?;
    }
    ensure!(!plan.is_empty(), "missing thread join after checking panic types");
    let mut sites = vec![];
    for (path, spans) in plan {
        let original = src.join(&path);
        let mut code = fs::read_to_string(&original)?;
        let mut limit = code.len();
        for (lo, (hi, kind)) in spans.into_iter().rev() {
            ensure!(lo < hi && hi <= limit, "overlapping panic payloads");
            let name = code.get(lo..hi).context("invalid payload boundaries")?;
            let new = if kind.starts_with("merged_") {
                mixed::expression(name)?
            } else {
                syn::parse_str::<syn::Ident>(name).context("expected a single panic binding")?;
                format!("crate::{MODULE}::IntoPayload::payload({name})")
            };
            code.replace_range(lo..hi, &new);
            limit = lo;
            sites.push(json!({"file":path,"byte":lo,"handle":kind}));
        }
        fs::write(original, code)?;
    }
    let lib = src.join("lib.rs");
    // Append the helper inline. The location audit compares every
    // staged Rust file with its original and checks new tokens as well.
    fs::write(&lib, fs::read_to_string(&lib)? + &format!("\nmod {MODULE} {{\n{HELPER}\n}}\n"))?;
    for test in [false, true] {
        r.mir_mode(id, p, src, test).context("Rust rejected the join payload conversion")?;
    }
    if let Some(proof) = &mut merged {
        proof.verify(src, id, p, r)?;
    }
    let mut change = json!({"rule":"abort on thread panic","classification":"experimental","sites":sites,
        "helper_sha256":digest_bytes(HELPER.as_bytes()),
        "verification":"Rustc resolved the standard join and the use of its error in library and test modes. Both staged Rust variants typecheck.",
        "limit":"Rattle aborts the process on panic. No unwind, recovery or unwinding destructors. Rust keeps the original payload and resumes unwinding."});
    if let Some(proof) = merged {
        change["mixed_results"] = proof.report;
    }
    Ok(change)
}

#[cfg(test)]
mod tests;
