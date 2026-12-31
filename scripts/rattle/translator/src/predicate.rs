//! Lift an anonymous predicate from the required method of a private
//! slice trait to the trait. The consumer already names the predicate.
//! Keep calls, bodies, concrete iterator types and the original laziness.
use crate::{graph::Package, resolve::Resolver, storage::at, test_scope::TestScope};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};
mod syntax;
#[cfg(test)]
mod tests;
mod verify;

const PARAM: &str = "__RtPredicate";

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Use {
    owner: String,
    receiver: String,
    element: String,
    predicate: String,
}
#[derive(Debug, Eq, PartialEq)]
struct Family {
    file: PathBuf,
    name: String,
    arity: usize,
    method: String,
    declaration: usize,
    signature: usize,
    implementations: BTreeMap<String, (usize, usize)>,
    uses: BTreeMap<Use, Vec<(usize, usize, usize)>>,
}
type Plan = BTreeMap<String, Family>;

fn position(src: &Path, file: &Path, record: &str) -> Result<usize> {
    let (path, byte) = at(src, record)?;
    ensure!(path.strip_prefix(src)? == file, "private predicate trait spans several files");
    Ok(byte)
}

fn plan(src: &Path, rows: &str, lifted: bool) -> Result<Plan> {
    let state = if lifted { "lifted" } else { "required" };
    let rows = rows
        .lines()
        .filter(|line| line.starts_with("predicate_"))
        .map(|line| line.split('\t').collect::<Vec<_>>())
        .collect::<Vec<_>>();
    let mut plan = Plan::new();
    for fields in &rows {
        let ["predicate_method", path, mode, decl, method, name, arity, count] = fields.as_slice() else { continue };
        if *mode != state {
            continue;
        }
        let (file, declaration) = at(src, decl)?;
        let file = file.strip_prefix(src)?.to_path_buf();
        let at = |pos: &str| position(src, &file, pos);
        let signature = at(method)?;
        let mut implementations = BTreeMap::new();
        let mut uses = BTreeMap::<Use, Vec<_>>::new();
        for row in rows.iter().filter(|r| r.get(1) == Some(path)) {
            match row.as_slice() {
                ["predicate_impl", _, id, header, item] => {
                    ensure!(
                        implementations.insert(id.to_string(), (at(header)?, at(item)?)).is_none(),
                        "ambiguous slice predicate implementation"
                    );
                }
                ["predicate_use", _, a, b, owner, receiver, element, parameter, call] => {
                    let key = Use {
                        owner: owner.to_string(),
                        receiver: receiver.to_string(),
                        element: element.to_string(),
                        predicate: parameter.to_string(),
                    };
                    uses.entry(key).or_default().push((at(a)?, at(b)?, at(call)?));
                }
                ["predicate_method", ..] => (),
                _ => bail!("unsupported consumer of private predicate trait {path}"),
            }
        }
        ensure!(
            implementations.len() == count.parse::<usize>()? && !implementations.is_empty() && !uses.is_empty(),
            "incomplete slice trait consumers for {path}"
        );
        for sites in uses.values_mut() {
            sites.sort_unstable();
        }
        let group = Family {
            file,
            name: path.rsplit("::").next().context("unnamed trait")?.into(),
            arity: arity.parse()?,
            method: name.to_string(),
            declaration,
            signature,
            implementations,
            uses,
        };
        ensure!(plan.insert(path.to_string(), group).is_none(), "duplicate private predicate trait");
    }
    Ok(plan)
}

pub fn candidate(records: &str) -> bool {
    records.lines().any(|l| l.starts_with("predicate_method\t") && l.split('\t').nth(2) == Some("required"))
}

fn validate(before: &Plan, after: &Plan) -> Result<()> {
    ensure!(before.keys().eq(after.keys()), "unexpected predicate traits after translation");
    for (name, decl) in before {
        let now = &after[name];
        ensure!(
            decl.name == now.name
                && decl.file == now.file
                && decl.method == now.method
                && decl.arity == now.arity
                && decl.implementations.keys().eq(now.implementations.keys())
                && decl.uses.iter().map(|(k, v)| (k, v.len())).eq(now.uses.iter().map(|(k, v)| (k, v.len()))),
            "changed trait, impl or supplying predicate after translation of {name}"
        );
    }
    Ok(())
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, records: &str) -> Result<Value> {
    let first = plan(src, records, false)?;
    let (other, _) = TestScope::inspect(id, p, r, || r.discover_mode(id, p, src, !p.test))?;
    let second = plan(src, &other.context("predicate trait requires both configurations")?, false)?;
    ensure!(!first.is_empty() && first == second, "predicate trait changes under cfg(test)");
    let library = r.forward(id, p, src, false)?;
    let tests = r.forward(id, p, src, true)?;
    let before = [r.qualified_mir(id, p, src, false)?, r.qualified_mir(id, p, src, true)?];
    let (edits, types) = syntax::stage(src, &first)?;
    let mut after = vec![];
    let mut hashes = vec![];
    let mut renumbered = vec![];
    for (test, old) in [false, true].into_iter().zip(before) {
        r.check_lints(id, p, src, test)?;
        let facts = r.discover_mode(id, p, src, test)?;
        ensure!(!candidate(&facts), "partly lifted predicate");
        validate(&first, &plan(src, &facts, true)?)?;
        let now = r.qualified_mir(id, p, src, test)?;
        renumbered.push(verify::compare(&old, &now, &first, &types)?);
        hashes.push(r.mir_digest(id, p, src, test, &now)?);
        after.push(r.forward(id, p, src, test)?);
    }
    let tracked = crate::script::check_forward_locations(&p.src, src, &library, Some(&tests), &after)?;
    Ok(json!({"rule":"private iterator predicate","classification":"compatibility","sites":edits,
        "rust_mir_sha256":hashes,"renumbered_allocations":renumbered,"tracked_references":tracked,
        "verification":"Local predicate, slice implementations and uses resolved in both configurations. Qualified MIR checked after moving the type parameter."}))
}
