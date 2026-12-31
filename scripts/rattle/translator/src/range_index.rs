//! A custom two-field selector can index a slice by delegating to Range.
//! Rattle puts that operation on the selector, with a borrowed output. Keep
//! its original conversion intact and prove the link to the range fields.
mod render;
mod syntax;
#[cfg(test)]
mod tests;

use crate::{graph::Package, resolve::Resolver, storage::at, test_scope::TestScope};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
};

#[derive(Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Index {
    element: String,
    mutable: bool,
    position: usize,
}

#[derive(Debug, Eq, PartialEq)]
struct Selector {
    file: PathBuf,
    definition: usize,
    method: usize,
    name: String,
    from: Option<usize>,
    indices: BTreeSet<Index>,
}

type Families = BTreeMap<String, Selector>;
pub const MANIFEST: &str = "range_index.json";

fn parse(src: &Path, facts: &str) -> Result<(Families, usize)> {
    let mut families = Families::new();
    let mut conversions = BTreeMap::new();
    let mut impls = Vec::new();
    let mut uses = Vec::new();
    for line in facts.lines().filter(|row| row.starts_with("selector_")) {
        let cols = line.split('\t').collect::<Vec<_>>();
        match cols.as_slice() {
            ["selector_refused", op, site] => bail!("unsupported custom slice selector {op} at {site}"),
            ["selector_impl", ..] => impls.push(cols),
            ["selector_use", id, kind] => uses.push((*id, *kind)),
            ["selector_external", id, kind] => bail!("explicit {kind} call on imported slice selector {id}"),
            ["selector_from", id, site] => {
                ensure!(conversions.insert(*id, *site).is_none(), "ambiguous selector conversion")
            }
            _ => bail!("invalid selector evidence"),
        }
    }
    let mut positions = BTreeSet::new();
    for row in impls {
        let ["selector_impl", id, op, elem, site, decl, method, via, name] = row.as_slice() else {
            bail!("invalid selector declaration")
        };
        let (file, position) = at(src, site)?;
        ensure!(positions.insert((file.clone(), position)), "repeated selector declaration");
        let local = |p: &str| -> Result<usize> {
            let (other, n) = at(src, p)?;
            ensure!(file == other, "selector components must be in one source module");
            Ok(n)
        };
        let definition = local(decl)?;
        let method = local(method)?;
        let from = match *via {
            "from" => Some(local(conversions.get(*id).context("missing Range conversion")?)?),
            "direct" => None,
            _ => bail!("unexpected selector conversion"),
        };
        let mutable = match *op {
            "index" => false,
            "index_mut" if *elem != "str" => true,
            _ => bail!("unsupported selector operation"),
        };
        let family = families.entry(id.to_string()).or_insert_with(|| Selector {
            file: file.clone(),
            definition,
            method,
            name: name.to_string(),
            from,
            indices: BTreeSet::new(),
        });
        ensure!(
            family.file == file
                && family.definition == definition
                && family.method == method
                && family.name == *name
                && family.from == from,
            "selector has conflicting conversions"
        );
        ensure!(!family.indices.iter().any(|e| e.element == *elem && e.mutable == mutable), "duplicate slice selector");
        family.indices.insert(Index { element: elem.to_string(), mutable, position });
    }
    let mut count = 0;
    for (id, kind) in uses {
        if families.contains_key(id) {
            ensure!(kind == "bracket", "explicit {kind} call on slice selector {id}");
            count += 1;
        }
    }
    Ok((families, count))
}

pub fn candidate(records: &str) -> bool {
    records.lines().any(|s| {
        s.starts_with("selector_impl\t") || s.starts_with("selector_refused\t") || s.starts_with("selector_external\t")
    })
}

pub struct Plan {
    files: Vec<render::Module>,
    calls: [usize; 2],
}

pub fn check(src: &Path, id: &str, package: &Package, resolver: &Resolver<'_>) -> Result<Plan> {
    let query = |test| resolver.discover_mode(id, package, src, test);
    let (first, count) = parse(src, &query(package.test)?)?;
    let (second, _) = TestScope::inspect(id, package, resolver, || query(!package.test))?;
    let (other, extra) = parse(src, &second.context("custom indexing requires library and test evidence")?)?;
    ensure!(!first.is_empty() && first == other, "custom slice selectors differ between configurations");
    crate::script::check_staged_locations(src, id, package, resolver)?;
    let mut modules = BTreeMap::<_, Vec<_>>::new();
    for (path, selector) in &first {
        modules.entry(&selector.file).or_default().push((path.as_str(), selector));
    }
    let mut files = Vec::new();
    for (file, families) in modules {
        files.push(render::prepare(file, &families)?);
    }
    let calls = if package.test { [extra, count] } else { [count, extra] };
    Ok(Plan { files, calls })
}

impl Plan {
    pub fn finish(self, src: &Path) -> Result<Value> {
        let mut modules = Vec::new();
        for module in self.files {
            modules.push(module.write(src)?);
        }
        let report = json!({
            "rule":"borrowed range selectors","classification":"experimental",
            "brackets":{"library":self.calls[0],"tests":self.calls[1]},"modules":modules,
            "verification":"Rustc resolved the index traits, local Copy selector, range conversion and direct uses in both configurations. Rattle checks the generated field and slice contracts at proof time.",
            "limit":"Bracket syntax only. Explicit Index calls and generic Index bounds are outside this interface. Check the proof verdict separately."
        });
        crate::save_json(&src.parent().context("missing selector stage")?.join(MANIFEST), &report)?;
        Ok(report)
    }
}
