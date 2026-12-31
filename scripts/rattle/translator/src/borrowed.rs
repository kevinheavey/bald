//! Translate a shared reference to a private, unsized transparent wrapper
//! into a nominal value containing the same borrowed slice. Never erase
//! the newtype, manufacture a lifetime, or allocate storage for the data.
use crate::{graph::Package, reports::digest_bytes, resolve::Resolver, storage::at};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
};

mod syntax;
#[cfg(test)]
mod tests;
mod tokens;

#[derive(Debug, Eq, PartialEq)]
struct Shape {
    source: PathBuf,
    name: usize,
    slice: String,
    size: usize,
    align: usize,
    definition: String,
}

#[derive(Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Site {
    source: PathBuf,
    lo: usize,
    hi: usize,
    op: String,
}

struct Evidence {
    shape: Shape,
    sites: BTreeMap<Site, usize>,
    calls: Vec<String>,
}

fn read(src: &Path, rows: &str, after: bool) -> Result<Evidence> {
    let mut shape = None;
    let mut sites = BTreeMap::new();
    let mut calls = Vec::new();
    let mut clones = 0;
    let mut complete = false;
    for row in rows.lines() {
        ensure!(!complete, "ambiguous borrowed wrapper");
        let fields = row.split('\t').collect::<Vec<_>>();
        match fields.as_slice() {
            ["shape", phase, loc, slice, size, align, def] => {
                ensure!(phase.parse::<bool>()? == after && shape.is_none(), "wrong borrowed wrapper shape");
                let (source, name) = at(src, loc)?;
                shape = Some(Shape {
                    source,
                    name,
                    slice: slice.to_string(),
                    size: size.parse()?,
                    align: align.parse()?,
                    definition: def.to_string(),
                });
            }
            ["site", op, start, end] => {
                ensure!(
                    matches!(*op, "impl" | "reference" | "constructor" | "reborrow"),
                    "unknown borrowed slice edit"
                );
                let (source, lo) = at(src, start)?;
                let (other, hi) = at(src, end)?;
                ensure!(source == other && lo < hi, "invalid borrowed slice span");
                *sites.entry(Site { source, lo, hi, op: op.to_string() }).or_default() += 1;
            }
            ["call", _, _] => calls.push(row.to_owned()),
            ["clone"] => clones += 1,
            ["complete"] => complete = true,
            ["foreign" | "unknown_abi", name] => bail!("borrowed wrapper requires a closed Rust ABI at {name}"),
            ["unsupported", reason, loc] => bail!("borrowed wrapper needs review at {loc}: {reason}"),
            _ => bail!("invalid borrowed wrapper evidence"),
        }
    }
    ensure!(complete && clones == usize::from(after), "missing or externally visible borrowed wrapper");
    ensure!(sites.keys().filter(|s| s.op == "impl").count() == 1, "need one inherent wrapper implementation");
    ensure!(sites.keys().any(|s| s.op == "constructor"), "missing direct shared slice constructor");
    Ok(Evidence { shape: shape.context("missing wrapper layout")?, sites, calls })
}

impl Evidence {
    fn compare(&self, after: &Self) -> Result<Value> {
        let (a, b) = (&self.shape, &after.shape);
        ensure!(
            a.definition == b.definition
                && a.source == b.source
                && a.slice == b.slice
                && a.size == b.size
                && a.align == b.align,
            "changed borrowed wrapper identity or layout"
        );
        let count = |e: &Self| e.sites.iter().filter(|(s, _)| s.op == "constructor").map(|(_, n)| *n).sum::<usize>();
        ensure!(count(self) == count(after), "changed number of borrowed wrapper constructors");
        if self.calls != after.calls {
            let i = self.calls.iter().zip(&after.calls).take_while(|(a, b)| a == b).count();
            bail!("changed borrowed wrapper call or field observation at record {i}");
        }
        Ok(json!({"definition":a.definition,"constructors":count(self),
            "observations":self.calls.len(),"sha256":digest_bytes(self.calls.join("\n").as_bytes())}))
    }
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, rows: &str) -> Result<Option<Value>> {
    let mut names = rows.lines().filter_map(|s| s.strip_prefix("borrowed_candidate\t"));
    let Some(name) = names.next() else { return Ok(None) };
    ensure!(names.next().is_none(), "multiple unsized wrappers require a joint translation");
    let inspect = |test, after| read(src, &r.borrowed(id, p, src, test, name)?, after);
    let before = [inspect(false, false)?, inspect(true, false)?];
    let shape = &before[0].shape;
    let other = &before[1].shape;
    ensure!(
        before[0].sites == before[1].sites
            && shape.source == other.source
            && shape.name == other.name
            && shape.slice == other.slice
            && shape.size == other.size
            && shape.align == other.align,
        "borrowed wrapper or reference sites differ under cfg(test)"
    );
    let tracking = [r.forward(id, p, src, false)?, r.forward(id, p, src, true)?];
    let plan = syntax::plan(src, &before[0])?;
    // Check external type fragments separately. A macro may match a
    // reference with a different rule, or use one capture multiple times.
    // Expansion precedes type checking, so this does not need a stub type.
    let expand = |test| r.expansion(id, p, src, test, false);
    let fragments = plan.edits.iter().filter(|e| e.copies != 0).collect::<Vec<_>>();
    if !fragments.is_empty() {
        let old = [expand(false)?, expand(true)?];
        plan.write(true)?;
        for (test, old) in [false, true].into_iter().zip(old) {
            tokens::compare(&old, &expand(test)?, &fragments)?;
        }
    }
    plan.write(false)?;
    let mut checked = Vec::new();
    let mut after = Vec::new();
    for (test, old) in [false, true].into_iter().zip(&before) {
        r.check_lints(id, p, src, test)?;
        checked.push(old.compare(&inspect(test, true)?)?);
        after.push(r.forward(id, p, src, test)?);
    }
    let tracked = crate::script::check_forward_locations(&p.src, src, &tracking[0], Some(&tracking[1]), &after)?;
    let mut sites = Vec::new();
    for edit in plan.edits {
        sites.push(json!({"file":edit.path.strip_prefix(src)?,"byte":edit.start,
            "before":edit.old,"after":edit.new,"type_occurrences":edit.copies}));
    }
    Ok(Some(json!({"rule":"shared slice wrapper","classification":"experimental","type":name,
        "slice":shape.slice,"size":shape.size,"align":shape.align,"sites":sites,
        "library":checked[0],"test":checked[1],"tracked_references":tracked,
        "verification":"Rust slice representation, reference expansions, resolved calls and fields in both configurations.",
        "limit":"Private transparent shared slices only. Check native execution and each constructor's safety preconditions separately."})))
}
