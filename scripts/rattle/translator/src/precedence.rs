//! Put the path that carries an associated equality first when two
//! supertraits reach the same projection. Qualify a mutable call on a
//! blanket receiver when the implementing trait has a namesake method.
//! Never synthesize a bound or choose an implementation by its spelling.
use crate::{graph::Package, reports::digest_bytes, resolve::Resolver, storage::at};
use anyhow::{Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

mod edit;
#[cfg(test)]
mod tests;

fn offset(pos: &str) -> Option<usize> {
    pos.rsplit_once(':')?.1.parse().ok()
}

pub(crate) fn candidate(rows: &str) -> bool {
    rows.lines().any(|l| {
        if l.starts_with("bound_method\t") {
            return true;
        }
        let Some(data) = l.strip_prefix("parent_order\t") else { return false };
        let mut fields = data.split('\t');
        let a = fields.nth(1).and_then(offset);
        let b = fields.nth(1).and_then(offset);
        !matches!((a,b),(Some(x),Some(y)) if x<y)
    })
}

#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Selection {
    Parents { weak: usize, strong: usize },
    Call { recv: usize, member: usize, path: String },
}

#[derive(Default, PartialEq, Eq)]
struct Plan {
    files: BTreeMap<PathBuf, Vec<Selection>>,
    facts: Vec<String>,
}

impl Plan {
    fn parse(src: &Path, rows: &str) -> Result<Self> {
        let mut plan = Self::default();
        for row in rows.lines().filter(|s| {
            s.starts_with("parent_order\t") || s.starts_with("bound_method\t") || s.starts_with("bound_qualified\t")
        }) {
            let fields = row.split('\t').collect::<Vec<_>>();
            let (file, edit, fact) = match fields.as_slice() {
                ["parent_order", owner, a, first, b, second, assoc, witness] => {
                    let (file, strong) = at(src, a)?;
                    let (other, weak) = at(src, b)?;
                    ensure!(file == other && strong != weak && first != second, "ambiguous supertrait paths");
                    (
                        file,
                        (strong > weak).then_some(Selection::Parents { weak, strong }),
                        format!("supertraits {owner} {first} {second} {assoc} = {witness}"),
                    )
                }
                [kind @ ("bound_method" | "bound_qualified"), begin, name, selected, alternative, caller] => {
                    let (file, recv) = at(src, begin)?;
                    let (other, member) = at(src, name)?;
                    ensure!(file == other && selected != alternative, "ambiguous trait method");
                    (
                        file,
                        (*kind == "bound_method").then(|| Selection::Call { recv, member, path: selected.to_string() }),
                        format!("method {caller} {selected} competing with {alternative}"),
                    )
                }
                _ => bail!("malformed trait resolution evidence"),
            };
            plan.facts.push(format!("{} {fact}", file.strip_prefix(src)?.display()));
            if let Some(e) = edit {
                plan.files.entry(file).or_default().push(e);
            }
        }
        plan.facts.sort();
        for edits in plan.files.values_mut() {
            edits.sort();
            edits.dedup();
        }
        Ok(plan)
    }
}

pub(crate) fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<Value> {
    let inspect = |test| Plan::parse(src, &r.discover_mode(id, p, src, test)?);
    let plan = inspect(false)?;
    ensure!(
        !plan.files.is_empty() && plan == inspect(true)?,
        "trait resolution candidates disappeared or differ under cfg(test)"
    );
    let track = || -> Result<[String; 2]> { Ok([r.forward(id, p, src, false)?, r.forward(id, p, src, true)?]) };
    let before = track()?;
    let mir = |test| r.dispatch_mir(id, p, src, test, false);
    let reference = [mir(false)?, mir(true)?];
    let mut swaps = 0;
    let mut calls = 0;
    for (file, edits) in &plan.files {
        let input = fs::read_to_string(file)?;
        let output = edit::rewrite(&input, edits)?;
        fs::write(file, output)?;
        for edit in edits {
            match edit {
                Selection::Parents { .. } => swaps += 1,
                Selection::Call { .. } => calls += 1,
            }
        }
    }
    let mut checks = json!({});
    for (test, old) in [false, true].into_iter().zip(reference) {
        let current = inspect(test)?;
        ensure!(
            current.files.is_empty() && current.facts == plan.facts,
            "supertrait equality or resolved method changed"
        );
        let new = mir(test)?;
        ensure!(new == old, "trait resolution changed qualified MIR (test={test})");
        let stable =
            if test && new.contains("test::types::TestDesc {") { r.dispatch_mir(id, p, src, test, true)? } else { new };
        checks[if test { "test" } else { "library" }] = json!({"mir_sha256":digest_bytes(stable.as_bytes())});
    }
    let (tracked, unread) = crate::script::check_read_locations(src, src, &before, &track()?)?;
    Ok(json!({"rule":"trait resolution","swaps":swaps,"qualified_calls":calls,"evidence":plan.facts,
        "checks":checks,"tracked_references":tracked,"unread_sources":unread,
        "verification":"Resolved supertrait equalities, method identities, inputs and caller locations in both Rust configurations. Identical qualified MIR at level two with inlining disabled.",
        "limit":"The order of supertrait bounds can change. No trait object vtable layout or cross-language ABI guarantee."}))
}
