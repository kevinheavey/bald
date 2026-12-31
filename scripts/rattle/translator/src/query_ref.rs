//! Some generic lookup APIs accept either a borrowed view or a reference
//! to that view. Only translate a closed, copied scalar lookup, with
//! independent code-generation controls for the exact two instantiations.
use crate::{
    graph::Package,
    projection::Executable,
    resolve::{BodyRule, Resolver},
    storage::at,
};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

mod object;
#[cfg(test)]
mod tests;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Operation {
    map: String,
    method: String,
    query: String,
    value: String,
}

#[derive(Debug, PartialEq, Eq)]
struct Site {
    file: PathBuf,
    byte: usize,
    borrowed: bool,
    operation: Operation,
    signature: String,
}

type Plan = BTreeMap<String, Site>;

fn inspect(src: &Path, rows: &str, controls: bool) -> Result<Plan> {
    let mut plan = Plan::new();
    for row in rows.lines().filter_map(|s| s.strip_prefix("query_ref\t")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        let [kind, stage, id, start, method, map, key, value, fp] = fields.as_slice() else {
            bail!("malformed query record");
        };
        ensure!(
            *kind == if controls { "control" } else { "closure" } && fp.parse::<u128>().is_ok(),
            "invalid query control"
        );
        let borrowed = match *stage {
            "borrowed" => true,
            "direct" => false,
            _ => bail!("unsupported query form"),
        };
        let (file, byte) = at(src, start)?;
        let operation = Operation {
            map: map.to_string(),
            method: method.to_string(),
            query: key.to_string(),
            value: value.to_string(),
        };
        let site = Site { file, byte, borrowed, operation, signature: fp.to_string() };
        ensure!(plan.insert(id.to_string(), site).is_none(), "duplicate query closure");
    }
    Ok(plan)
}

fn control(r: &Resolver<'_>, id: &str, p: &Package, op: &Operation, old: &str, new: &str) -> Result<Value> {
    let temp = tempfile::tempdir()?;
    let src = temp.path().join("src");
    fs::create_dir(&src)?;
    let Operation { map, method, query, value } = op;
    syn::parse_str::<syn::TypePath>(map)?;
    syn::parse_str::<syn::Ident>(method)?;
    syn::parse_str::<syn::Ident>(value)?;
    ensure!(matches!(query.as_str(), "[u8]" | "str"), "unrecognized borrowed lookup type");
    let mut code = String::new();
    for (name, arg) in [("original", "key"), ("borrowed", "&key")] {
        code.push_str(&format!(
            "#[unsafe(no_mangle)]\n#[inline(never)]\npub fn __bald_{name}(map: &{map}, key: &{query}) -> Option<{value}> {{ (*map).{method}({arg}).copied() }}\n"
        ));
    }
    fs::write(src.join("lib.rs"), code)?;
    // Do not rely on the pretty-printed type. Check the resolved method,
    // all generic arguments including defaults, and both concrete types.
    let records = inspect(&src, &r.discover_mode(id, p, &src, false)?, true)?;
    ensure!(
        records.len() == 2
            && [false, true].into_iter().zip([old, new]).all(|(extra, fp)| records
                .values()
                .any(|s| s.operation == *op && s.borrowed == extra && s.signature == fp)),
        "Rust lookup controls did not resolve to the actual calls"
    );
    object::compare(&r.query_object(id, p, &src)?)
        .with_context(|| format!("checking {map}::{method} with {query} and &{query}"))
}

fn caller(rows: &str, plan: &Plan) -> Result<String> {
    let mut routes = plan.iter().filter_map(|(id, s)| s.borrowed.then_some(id.as_str())).collect::<BTreeSet<_>>();
    let mut body = String::new();
    for line in rows.split_inclusive('\n') {
        if let Some(id) = line.strip_prefix("query_route\t") {
            ensure!(routes.remove(id.trim_end()), "unexpected query borrow");
        } else {
            body.push_str(line);
        }
    }
    ensure!(routes.is_empty(), "unverified query borrow");
    Ok(body)
}

fn edits(plan: &Plan) -> Result<BTreeMap<PathBuf, BTreeSet<usize>>> {
    let mut files: BTreeMap<PathBuf, BTreeSet<usize>> = BTreeMap::new();
    for site in plan.values().filter(|s| !s.borrowed) {
        ensure!(files.entry(site.file.clone()).or_default().insert(site.byte), "duplicate query location");
    }
    ensure!(!files.is_empty(), "no direct query");
    for (file, positions) in &files {
        let mut source = fs::read_to_string(file)?;
        for &pos in positions.iter().rev() {
            ensure!(source.is_char_boundary(pos), "invalid query span");
            source.insert(pos, '&');
        }
        fs::write(file, source)?;
    }
    Ok(files)
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, rows: &str) -> Result<Value> {
    let plan = inspect(src, rows, false)?;
    let check = |test| inspect(src, &r.discover_mode(id, p, src, test)?, false);
    ensure!(check(!p.test)? == plan, "lookup configuration differs in tests");
    let collect = |plan: &Plan| {
        Executable::collect(|test, remap| {
            let rows = r.executable_fingerprints(id, p, src, test, remap, BodyRule::Queries)?;
            caller(&rows, plan)
        })
    };
    for test in [false, true] {
        r.check_lints(id, p, src, test)?;
    }
    let before = collect(&plan)?;
    let files = edits(&plan)?;
    for test in [false, true] {
        r.check_lints(id, p, src, test)?;
    }
    let post = check(false)?;
    ensure!(post == check(true)? && plan.keys().eq(post.keys()), "lookup inventory changed");
    let mut controls = BTreeMap::new();
    let mut sites = vec![];
    for (owner, old) in &plan {
        let new = &post[owner];
        let delta = files.get(&old.file).map_or(0, |v| v.range(..old.byte).count());
        ensure!(
            old.file == new.file
                && old.byte.checked_add(delta) == Some(new.byte)
                && old.operation == new.operation
                && new.borrowed,
            "changed query expression"
        );
        if old.borrowed {
            ensure!(old.signature == new.signature, "existing borrowed query changed");
            continue;
        }
        ensure!(old.signature != new.signature, "unchanged generic query dispatch");
        let op = &old.operation;
        let evidence = match controls.entry((op, old.signature.as_str(), new.signature.as_str())) {
            std::collections::btree_map::Entry::Vacant(slot) => {
                slot.insert(control(r, id, p, op, &old.signature, &new.signature)?)
            }
            std::collections::btree_map::Entry::Occupied(slot) => slot.into_mut(),
        };
        sites.push(json!({"file":old.file.strip_prefix(src)?,"byte":old.byte,"receiver":op.map,"query":op.query,
            "method":op.method,"value":op.value,"before":old.signature,"after":new.signature,"control":evidence}));
    }
    before.verify(&collect(&post)?,src,p,"borrowed lookup",json!({
        "rule":"borrow concrete lookup key","classification":"experimental","sites":sites,
        "verification":"Checked both concrete Rust lookup controls for identical x86-64 instructions and relocation targets. Compared all typed Rust callers after removing one extra reference and restoring the original method arguments.",
        "limit":"Closures over a borrowed string or byte slice with an external inherent lookup and a copied integer. The control is specific to this toolchain and target. Validate Rattle execution separately."
    }))
}
