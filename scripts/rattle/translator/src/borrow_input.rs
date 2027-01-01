//! Translate an AsRef or AsMut byte input to a parameter representing
//! the reference itself. Stock Rattle does not permit str
//! or [u8] as the concrete pointee of a type parameter, even with ?Sized.
mod headers;
#[cfg(test)]
mod tests;

use crate::{graph::Package, reports::digest_bytes, resolve::Resolver, storage::at};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    ops::Range,
    path::{Path, PathBuf},
};
use syn::visit::Visit;

const HELPER: &str = include_str!("borrow_input/views.rs.in");
const UNIQUE: &str = include_str!("borrow_input/unique.rs.in");
const KEY: &str = include_str!("borrow_input/key.rs.in");
type Site = (PathBuf, usize);
type Plan = BTreeMap<Site, Input>;
type Edit = (Range<usize>, String);
type Changes = BTreeMap<PathBuf, Vec<Edit>>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Parent {
    From,
    Index,
}

#[derive(Default, Debug, Clone, PartialEq, Eq)]
struct Input {
    owner: String,
    index: usize,
    parent: Option<Parent>,
    mutable: bool,
    views: BTreeSet<Site>,
    forwarded: BTreeMap<Site, Site>,
}

fn inventory(src: &Path, rows: &str, after: bool) -> Result<Plan> {
    let mut plan = Plan::new();
    for row in rows.lines().filter_map(|r| r.strip_prefix("borrow_input\t")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        let [def, index, kind_of_parent, generated, mutable, owner, kind, site, target] = fields.as_slice() else {
            bail!("bad byte input record")
        };
        if generated.parse::<bool>()? != after {
            continue;
        }
        let def = at(src, def)?;
        let site = at(src, site)?;
        ensure!(def.0 == site.0, "byte input crossed modules");
        let (index, mutable) = (index.parse()?, mutable.parse()?);
        let parent = match *kind_of_parent {
            "method" => None,
            "from" => Some(Parent::From),
            "index" => Some(Parent::Index),
            _ => bail!("unresolved byte trait parent"),
        };
        let input = plan.entry(def).or_insert_with(|| Input {
            owner: owner.to_string(),
            index,
            parent,
            mutable,
            ..Input::default()
        });
        ensure!(
            input.owner == *owner && input.index == index && input.parent == parent && input.mutable == mutable,
            "ambiguous byte input"
        );
        ensure!(
            !mutable || (parent.is_none() && *kind == "view" && input.views.is_empty()),
            "nonunique mutable conversion"
        );
        match *kind {
            "view" if *target == "-" => ensure!(input.views.insert(site), "shared byte conversion"),
            "pass" => ensure!(input.forwarded.insert(site, at(src, target)?).is_none(), "shared byte forwarding"),
            _ => bail!("invalid byte input use"),
        }
    }
    Ok(plan)
}

// A single calling convention must cover the whole connected set,
// including sibling lookups which forward to the same method as Index.
fn indexed(plan: &Plan) -> BTreeSet<Site> {
    let mut keys: BTreeSet<_> =
        plan.iter().filter_map(|(s, i)| (i.parent == Some(Parent::Index)).then_some(s.clone())).collect();
    while !keys.is_empty() {
        let old = keys.len();
        for (site, arg) in plan {
            for target in arg.forwarded.values() {
                if keys.contains(site) || keys.contains(target) {
                    keys.insert(site.clone());
                    keys.insert(target.clone());
                }
            }
        }
        if keys.len() == old {
            break;
        }
    }
    keys
}

fn select(src: &Path, before: &Plan, tests: &Plan, keys: &BTreeSet<Site>) -> Result<(Plan, Changes)> {
    let mut inputs = Plan::new();
    let mut edits = BTreeMap::new();
    for file in before.keys().map(|(p, _)| p).collect::<BTreeSet<_>>() {
        let text = fs::read_to_string(file)?;
        let parsed = syn::parse_file(&text)?;
        let mut headers = headers::Headers::default();
        headers.visit_file(&parsed);
        for (def, input) in before.iter().filter(|(d, _)| d.0 == *file) {
            if tests.get(def) != Some(input) {
                continue;
            }
            let Some(mut local) = headers.edits(&text, def.1, input, keys.contains(def)) else { continue };
            for (_, lo) in &input.views {
                let (old, new) =
                    if input.mutable { ("as_mut", "__bald_bytes_mut") } else { ("as_ref", "__bald_bytes") };
                let end = lo + old.len();
                ensure!(text.get(*lo..end) == Some(old), "unmatched byte conversion");
                local.push((*lo..end, new.to_owned()));
            }
            for (range, _) in &local {
                let source = text.get(range.clone()).context("invalid byte input extent")?;
                ensure!(
                    !source.contains("/*") && !source.contains("//") && !source.contains('\n'),
                    "unsupported multiline or commented byte bound in {}",
                    file.strip_prefix(src)?.display()
                );
            }
            edits.insert(def.clone(), local);
            inputs.insert(def.clone(), input.clone());
        }
    }
    // Do not split a chain of forwarding functions across two conventions.
    loop {
        let mut excluded = BTreeSet::new();
        for (site, arg) in before.iter().chain(tests) {
            for target in arg.forwarded.values() {
                if inputs.contains_key(site) != inputs.contains_key(target) {
                    excluded.insert(target.clone());
                    excluded.insert(site.clone());
                }
            }
        }
        if excluded.is_empty() {
            break;
        }
        inputs.retain(|site, _| !excluded.contains(site));
    }
    let mut changes = Changes::new();
    for site in inputs.keys() {
        changes.entry(site.0.clone()).or_default().extend(edits.remove(site).context("missing byte bound")?);
    }
    Ok((inputs, changes))
}

fn relocated(plan: &Plan, edits: &Changes) -> Result<Plan> {
    let map = |(file, at): &Site| -> Result<Site> {
        let mut offset = *at;
        for (range, after) in edits.get(file).context("missing byte input edits")? {
            if range.end <= *at {
                offset = offset.checked_sub(range.len()).context("invalid byte offset")? + after.len();
            } else {
                ensure!(range.start >= *at, "overlapping byte input");
            }
        }
        Ok((file.clone(), offset))
    };
    let mut result = Plan::new();
    for (site, arg) in plan {
        let views = arg.views.iter().map(map).collect::<Result<_>>()?;
        let forwarded = arg.forwarded.iter().map(|(a, b)| Ok((map(a)?, map(b)?))).collect::<Result<_>>()?;
        ensure!(
            result.insert(map(site)?, Input { views, forwarded, ..arg.clone() }).is_none(),
            "overlapping byte parameters"
        );
    }
    Ok(result)
}

fn write(src: &Path, edits: &mut Changes, helper: &str) -> Result<Vec<Value>> {
    let root = src.join("lib.rs");
    let module = src.join("__bald_views.rs");
    ensure!(
        !module.try_exists()?
            && !module.with_extension("rt").try_exists()?
            && !src.join("__bald_views").try_exists()?,
        "byte view module collision"
    );
    let end = usize::try_from(fs::metadata(&root)?.len())?;
    // Keep the new definitions inside an existing source. Location checks
    // must still compare each staged file with its original counterpart.
    edits.entry(root).or_default().push((end..end, format!("\nmod __bald_views {{\n{helper}\n}}\n")));
    let mut sites = vec![];
    for (file, changes) in edits {
        let mut text = fs::read_to_string(file)?;
        let before = digest_bytes(text.as_bytes());
        changes.sort_by_key(|(r, _)| r.start);
        let mut limit = text.len();
        for (range, after) in changes.iter().rev() {
            ensure!(range.end <= limit && text.get(range.clone()).is_some(), "overlapping byte input edits");
            limit = range.start;
            text.replace_range(range.clone(), after);
        }
        sites.push(json!({"file":file.strip_prefix(src)?,"before":before,"after":digest_bytes(text.as_bytes()),"edits":changes.len()}));
        fs::write(file, text)?;
    }
    Ok(sites)
}

pub(super) fn apply(
    src: &Path,
    id: &str,
    p: &Package,
    r: &Resolver<'_>,
    records: &str,
    previous: &[Value],
) -> Result<Option<Value>> {
    let before = inventory(src, records, false)?;
    if before.is_empty() || p.edition == "2015" {
        return Ok(None);
    }
    let tests = inventory(src, &r.discover_mode(id, p, src, true)?, false)?;
    let keys = indexed(&before);
    let (chosen, mut edits) = select(src, &before, &tests, &keys)?;
    if chosen.is_empty() {
        return Ok(None);
    }
    let expected = relocated(&chosen, &edits)?;
    let old = [r.forward(id, p, src, false)?, r.forward(id, p, src, true)?];
    let mutable = chosen.values().filter(|v| v.mutable).count();
    let indexed = chosen.keys().filter(|k| keys.contains(*k)).count();
    let shared = chosen.len() - mutable - indexed;
    let mut helper = [(shared, HELPER), (mutable, UNIQUE), (indexed, KEY)]
        .into_iter()
        .filter_map(|(n, s)| (n > 0).then_some(s))
        .collect::<Vec<_>>()
        .join("\n");
    // A public view already represents the reference. Borrowing that
    // carrier again here would restrict the result to a local temporary.
    // Only the provider rule can certify the original AsRef<[u8]> body.
    let mut carrier = None;
    if shared > 0 {
        for prior in previous.iter().filter(|change| change["rule"] == "public byte slice carriers") {
            if let Some(name) = prior["details"]["shared_input"].as_str() {
                ensure!(carrier.replace(name).is_none(), "ambiguous byte input carrier");
                helper.push_str(&format!(
                    "
impl<'a> Bytes<'a> for {name}<'a> {{
    #[inline]
    fn __bald_bytes(self) -> &'a [u8] {{
        self.__bald_as_ref()
    }}
}}
"
                ));
            }
        }
    }
    let mut shared_inputs = BTreeMap::new();
    let mut key_inputs = BTreeMap::new();
    for (site, input) in &chosen {
        let exported = if keys.contains(site) {
            &mut key_inputs
        } else if carrier.is_some() && !input.mutable && input.parent.is_none() {
            &mut shared_inputs
        } else {
            continue;
        };
        let relative: String = serde_json::from_str(&input.owner)?;
        ensure!(relative.starts_with("::"), "unqualified byte input");
        ensure!(exported.insert(format!("{id}{relative}"), input.index).is_none(), "duplicate byte input");
    }
    let sites = write(src, &mut edits, &helper)?;
    let mut after = vec![];
    for test in [false, true] {
        r.check_lints(id, p, src, test)?;
        let rows = r.discover_mode(id, p, src, test)?;
        let actual = inventory(src, &rows, true)?;
        ensure!(
            actual == expected,
            "changed byte input conversion or forwarding in test={test}: expected {expected:?}, found {actual:?}"
        );
        after.push(r.forward(id, p, src, test)?);
    }
    let tracked = crate::script::check_forward_locations(&p.src, src, &old[0], Some(&old[1]), &after)?;
    Ok(Some(json!({
        "rule":"borrowed byte inputs","classification":"experimental","sites":sites,
        "parameters":chosen.len(),"views":chosen.values().map(|i|i.views.len()).sum::<usize>(),
        "forwarded":chosen.values().map(|i|i.forwarded.len()).sum::<usize>(),
        "from":chosen.values().filter(|i|i.parent==Some(Parent::From)).count(),
        "indices":chosen.values().filter(|i|i.parent==Some(Parent::Index)).count(),"tracked_references":tracked,
        "key_parameters":indexed,"key_inputs":key_inputs,
        "mutable":mutable,"helper_sha256":digest_bytes(helper.as_bytes()), "shared_carrier":carrier,
        "shared_inputs":shared_inputs,
        "verification":"rustc checked the view trait, each conversion site and each forwarding edge before and after translation in both library and test builds.",
        "limit":"The generic parameter becomes the borrow itself. Shared inputs support str, byte slices and sized AsRef values. A single AsMut conversion consumes a fresh mutable borrow. Check explicit generic arguments, implicit reborrows and other unsized callers separately."
    })))
}
