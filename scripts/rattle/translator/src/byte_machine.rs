//! Certify scalar construction in a byte-class DFA. Match the Rust
//! transition and its caller before any proof edits. The transition moves
//! unchanged into a Rust-dialect module so it can carry a postcondition.
//! No precondition is imposed on the safe entry point.
mod alphabet;
mod automaton;
pub(crate) mod conditions;
mod lookup;
pub(crate) mod operations;
mod reader;
mod render;
mod replacement;
mod stream;
mod syntax;
#[cfg(test)]
mod tests;
mod valid_text;
mod validation;

pub(crate) use syntax::same;

use crate::{graph::Package, resolve::Resolver, storage::at, test_scope::TestScope};
use anyhow::{Context, Result, ensure};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

#[derive(Debug, PartialEq, Eq)]
struct Sites {
    file: PathBuf,
    module: String,
    caller: usize,
    step: usize,
    call: usize,
    scalar: usize,
    widen: usize,
    constants: BTreeMap<usize, usize>,
    width: Option<reader::Observation>,
}

fn sites(src: &Path, records: &str) -> Result<Option<Sites>> {
    let mut candidates = records.lines().filter_map(|l| l.strip_prefix("byte_machine\t"));
    let Some(record) = candidates.next() else { return Ok(None) };
    // One invariant module per crate. Don't select an arbitrary machine.
    if candidates.next().is_some() {
        return Ok(None);
    }
    let fields = record.split('\t').collect::<Vec<_>>();
    let [module, caller, step, call, scalar, widen, pairs @ ..] = fields.as_slice() else {
        anyhow::bail!("truncated transition evidence");
    };
    let (file, caller) = at(src, caller)?;
    let local = |s: &str| -> Result<usize> {
        let (path, n) = at(src, s)?;
        ensure!(path == file, "transition crosses files");
        Ok(n)
    };
    let mut constants = BTreeMap::new();
    for pair in pairs.chunks(2) {
        let [site, def] = pair else { anyhow::bail!("missing table definition") };
        ensure!(constants.insert(local(site)?, local(def)?).is_none(), "duplicate table reference");
    }
    Ok(Some(Sites {
        width: reader::Observation::read(&file, caller, records)?,
        step: local(step)?,
        call: local(call)?,
        scalar: local(scalar)?,
        widen: local(widen)?,
        constants,
        module: (*module).into(),
        caller,
        file,
    }))
}

pub struct Plan {
    file: PathBuf,
    module: String,
    names: BTreeMap<&'static str, String>,
    original: Vec<String>,
    functions: [String; 2],
    transition: String,
    body: usize,
    windows: Vec<automaton::Window>,
    spelling: bool,
    validator: Option<lookup::Validation>,
    language: Option<validation::Validation>,
    prefix: Option<validation::dispatch::Dispatch>,
    casts: Option<validation::casts::Casts>,
    valid_text: Option<valid_text::Checked>,
    reader: Option<reader::Reader>,
    generic: bool,
}

pub fn check(src: &Path, id: &str, p: &Package, resolver: &Resolver<'_>, records: &str) -> Result<Option<Plan>> {
    if !records.lines().any(|line| line.starts_with("byte_machine\t")) {
        return Ok(None);
    }
    // Previous passes can move code since the discovery scan. Pair the
    // two current rustc observations, never a mixture of source offsets.
    let selected = resolver.discover_mode(id, p, src, p.test)?;
    let Some(s) = sites(src, &selected)? else { return Ok(None) };
    let text = fs::read_to_string(&s.file)?;
    let Some(mut plan) = syntax::recognize(&text, &s, &selected)? else { return Ok(None) };
    let (other, _) = TestScope::inspect(id, p, resolver, || resolver.discover_mode(id, p, src, !p.test))?;
    let test = other.context("byte decoder needs both library and test evidence")?;
    ensure!(sites(src, &test)?.as_ref() == Some(&s), "byte decoder differs by configuration");
    if let Some(lookup) = &plan.validator {
        lookup.verify(src, &plan.file, id, p, resolver, &test)?;
    }
    if let Some(validation) = &plan.language {
        validation.compare(&plan, &test)?;
        plan.prefix = validation::dispatch::Dispatch::select(src, validation, &plan.names, &selected, &test)?;
        plan.casts = validation::casts::Casts::select(&plan, src, &selected, &test)?;
    }
    if let Some(reader) = &plan.reader {
        for rows in [&selected, &test] {
            reader.check_calls(&plan.file, rows)?;
        }
        plan.valid_text = reader.verify(&plan, src, id, p, resolver)?;
    }
    crate::script::check_staged_locations(src, id, p, resolver)?;
    Ok(Some(plan))
}

impl Plan {
    pub fn stage_borrowed(
        &mut self,
        src: &Path,
        id: &str,
        p: &Package,
        r: &Resolver<'_>,
    ) -> Result<Option<serde_json::Value>> {
        let Some(text) = self.valid_text.as_mut() else { return Ok(None) };
        let edit = text.stage_borrowed(src, id, &self.names)?;
        if edit.is_some() {
            for test in [false, true] {
                r.check_lints(id, p, src, test)?;
            }
        }
        Ok(edit)
    }
}

#[cfg(test)]
pub(crate) fn project_validation(src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<serde_json::Value> {
    let rows = r.discover(id, p, src)?;
    let mut plan = check(src, id, p, r, &rows)?.context("missing selected decoder")?;
    ensure!(
        plan.language.is_some()
            && plan.casts.as_ref().is_some_and(|c| c.summary().len() == 7)
            && plan.valid_text.is_some(),
        "missing validation or conversion projections"
    );
    let projection = plan.stage_borrowed(src, id, p, r)?.context("missing sealed conversion receiver")?;
    plan.project(src, src, id)?;
    ensure!(plan.valid_text.as_ref().is_some_and(|t| t.uses_operations()), "missing two-copy insertion");
    Ok(projection)
}
