//! Boolean-dependent trait constants. Enumerate the two possible
//! implementations, and keep generic static calls on their original
//! selected implementation using an always-inlined forwarding method.
mod defaults;
mod provider;
#[cfg(test)]
mod value_tests;
mod values;

use crate::{graph::Package, resolve::Resolver, storage::at};
use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    ops::Range,
    path::{Path, PathBuf},
};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct Family {
    owner: String,
    prefix: String,
    key: String,
    flag: String,
    methods: BTreeSet<String>,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
enum Rule {
    Selector(Family),
    Defaults(Vec<defaults::Choice>),
    Constructor(values::Constructor),
}
type Registry = BTreeMap<String, Rule>;

pub fn candidate(facts: &str) -> bool {
    facts.lines().any(|l| {
        l.starts_with("boolean_candidate\t")
            || l.starts_with("boolean_default\t")
            || l.starts_with("boolean_value\tliteral\t")
    })
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Edit {
    end: usize,
    text: String,
    why: &'static str,
}
#[derive(Default, Debug, PartialEq, Eq)]
struct Edits(BTreeMap<PathBuf, BTreeMap<usize, Edit>>);

impl Edits {
    // A separate test module can contain additional calls. Absence from
    // the other HIR alone is inconclusive: the file could supply macro
    // input, include_bytes!, or a completely different binding.
    fn combine(
        &mut self,
        other: Edits,
        selected_test: bool,
        inputs: &BTreeMap<PathBuf, [bool; 2]>,
    ) -> Result<BTreeMap<PathBuf, &'static str>> {
        let mut conditional = BTreeMap::new();
        for file in self.0.keys().chain(other.0.keys()) {
            let a = self.0.get(file);
            let b = other.0.get(file);
            if a == b {
                continue;
            }
            let test = if a.is_some() { selected_test } else { !selected_test };
            let expected = [!test, test];
            ensure!(
                a.is_none() != b.is_none()
                    && inputs.get(file) == Some(&expected)
                    && a.or(b).is_some_and(|sites| sites
                        .values()
                        .all(|e| matches!(e.why, "static call" | "mapping function"))),
                "boolean declarations or calls vary under cfg(test) in {}",
                file.display()
            );
            conditional.insert(file.clone(), if test { "test" } else { "library" });
        }
        self.0.extend(other.0);
        Ok(conditional)
    }

    fn add(&mut self, src: &Path, file: &Path, range: Range<usize>, text: String, why: &'static str) -> Result<()> {
        let key = file.strip_prefix(src)?.to_owned();
        let change = Edit { end: range.end, text, why };
        ensure!(
            self.0.entry(key).or_default().insert(range.start, change).is_none(),
            "multiple bindings at a boolean edit in {}",
            file.display()
        );
        Ok(())
    }
    fn write(self, src: &Path, family: &Registry) -> Result<Vec<Value>> {
        let mut changes = vec![];
        let mut files = vec![];
        crate::specialize::files(src, &mut files)?;
        for file in files {
            let s = fs::read_to_string(&file)?;
            for rule in family.values() {
                if let Rule::Constructor(v) = rule {
                    ensure!(
                        !s.contains(&v.witness) && !s.contains(&v.member),
                        "reserved boolean value witness in {}",
                        file.display()
                    );
                }
                let Rule::Selector(rule) = rule else { continue };
                ensure!(!s.contains(&rule.prefix), "reserved boolean helper name in {}", file.display());
            }
        }
        for (file, edits) in self.0 {
            let path = src.join(&file);
            let mut text = fs::read_to_string(&path)?;
            let mut limit = text.len();
            for (start, edit) in edits.into_iter().rev() {
                ensure!(edit.end <= limit && text.get(start..edit.end).is_some(), "overlapping boolean edits");
                changes.push(json!({"file":file,"byte":start,"operation":edit.why,
                    "before":crate::reports::digest_bytes(&text.as_bytes()[start..edit.end]),
                    "after":crate::reports::digest_bytes(edit.text.as_bytes())}));
                text.replace_range(start..edit.end, &edit.text);
                limit = start;
            }
            fs::write(path, text)?;
        }
        Ok(changes)
    }
}

fn load<'a>(root: &Path, labels: impl Iterator<Item = &'a str>) -> Result<Registry> {
    let mut map = Registry::new();
    for label in labels {
        let path = root.join(label.trim_start_matches("//")).join("boolean.json");
        if path.try_exists()? {
            for (name, rule) in serde_json::from_slice::<Registry>(&fs::read(path)?)? {
                ensure!(map.get(&name).is_none_or(|old| old == &rule), "conflicting implementations of {name}");
                map.insert(name, rule);
            }
        }
    }
    Ok(map)
}

fn plan(src: &Path, facts: &str, imported: &Registry) -> Result<(Registry, Edits)> {
    let mut map = imported.clone();
    let mut edits = Edits::default();
    let mut providers = BTreeSet::new();
    let mut uses = BTreeMap::new();
    let mut impls = BTreeMap::new();
    for row in facts.lines() {
        if let Some(key) = row.strip_prefix("boolean_binding\t") {
            *uses.entry(key).or_insert(0usize) += 1;
        }
        if let Some(key) = row.strip_prefix("trait_impl\t") {
            *impls.entry(key).or_insert(0usize) += 1;
        }
    }
    for row in facts.lines().filter_map(|s| s.strip_prefix("boolean_candidate\t")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        let [site, tr, owner] = fields.as_slice() else { bail!("invalid boolean candidate") };
        ensure!(impls.get(site) == Some(&1), "ambiguous boolean implementation at {site}");
        let (file, n) = at(src, site)?;
        let family = provider::split(src, &file, n, (tr, owner), facts, &mut edits)
            .with_context(|| format!("unsupported boolean constant family {tr} for {owner}"))?;
        ensure!(map.insert(tr.to_string(), Rule::Selector(family)).is_none(), "multiple boolean owners for {tr}");
        providers.insert(*site);
    }
    defaults::declarations(src, facts, &mut map, &mut edits)?;
    values::declarations(src, facts, &mut map, &mut edits)?;
    values::before(facts, &map)?;
    for row in facts.lines().filter(|s| s.starts_with("boolean_")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        match fields.as_slice() {
            ["boolean_impl", site, tr] if !providers.contains(site) => {
                let Some(rule) = map.get(*tr) else { continue };
                ensure!(impls.get(site) == Some(&1), "ambiguous inherited flag at {site}");
                let (file, n) = at(src, site)?;
                match rule {
                    Rule::Selector(family) => provider::explicit(src, &file, n, family, &mut edits)?,
                    Rule::Defaults(choices) => defaults::explicit(src, &file, n, choices, &mut edits)?,
                    Rule::Constructor(_) => bail!("trait collides with a newtype constant {tr}"),
                }
            }
            ["boolean_use", site, tr, owner, method, kind] => {
                let Some(Rule::Selector(rule)) = map.get(*tr) else { continue };
                if rule.owner != *owner {
                    continue;
                }
                ensure!(
                    matches!(*kind, "direct" | "mapper") && rule.methods.contains(*method),
                    "unsupported generic use of {tr}::{method} for {owner} at {site}"
                );
                ensure!(uses.get(site) == Some(&1), "ambiguous generic call at {site}");
                let (file, n) = at(src, site)?;
                let span = n..n + method.len();
                ensure!(
                    fs::read_to_string(&file)?.get(span.clone()) == Some(*method),
                    "indirect boolean call at {site}"
                );
                let operation = if *kind == "direct" { "static call" } else { "mapping function" };
                edits.add(src, &file, span, format!("{}_{method}", rule.prefix), operation)?;
            }
            _ => {}
        }
    }
    Ok((map, edits))
}

pub fn apply(
    root: &Path,
    src: &Path,
    id: &str,
    p: &Package,
    labels: &BTreeMap<String, String>,
    resolver: &Resolver<'_>,
    forwarded: Option<&crate::forward::Applied>,
) -> Result<Option<Value>> {
    let stage = src.parent().context("missing stage")?;
    ensure!(stage.join("dispatch.json").try_exists()? == forwarded.is_some(), "missing dispatch evidence");
    let facts = resolver.discover(id, p, src)?;
    let imported = load(root, p.deps.iter().map(|d| labels[d].as_str()))?;
    if imported.is_empty() && !candidate(&facts) {
        return Ok(None);
    }
    let (families, mut edits) = plan(src, &facts, &imported)?;
    let (other, scope) =
        crate::test_scope::TestScope::inspect(id, p, resolver, || resolver.discover_mode(id, p, src, !p.test))?;
    let inputs = || -> Result<_> {
        let lib = resolver.staged_inputs(id, p, src, false)?;
        let test = resolver.staged_inputs(id, p, src, true)?;
        let mut files = vec![];
        crate::specialize::files(src, &mut files)?;
        let mut result = BTreeMap::new();
        for file in files {
            let key = format!("{:?}", file.canonicalize()?);
            result.insert(file.strip_prefix(src)?.to_owned(), [lib.contains(&key), test.contains(&key)]);
        }
        Ok(result)
    };
    let mut active = None;
    let mut conditional = BTreeMap::new();
    if let Some(other) = &other {
        let (also, same) = plan(src, other, &imported)?;
        ensure!(families == also, "boolean declarations or calls vary under cfg(test)");
        if edits != same {
            let before = inputs()?;
            conditional = edits.combine(same, p.test, &before)?;
            active = Some(before);
        }
    }
    let mut changes = edits.write(src, &families)?;
    let dispatch = resolver.check_overlay(crate::resolve::Layer::Combined, id, p, src, &scope)?;
    if let Some(first) = forwarded {
        first.recheck(p, src, &dispatch)?;
    }
    crate::save_json(&stage.join("boolean.json"), &json!(families))?;
    if values::present(&families) {
        values::check(&facts, &resolver.discover(id, p, src)?, &families)?;
        if let Some(extra) = other {
            values::check(&extra, &resolver.discover_mode(id, p, src, !p.test)?, &families)?;
        } else {
            ensure!(!values::required(&facts, &families)?, "missing test metadata for boolean newtype constants");
        }
    }
    if let Some(before) = active {
        ensure!(inputs()? == before, "boolean forwarding changed the selected source files");
        for change in &mut changes {
            let file: PathBuf = serde_json::from_value(change["file"].clone())?;
            if let Some(mode) = conditional.get(&file) {
                change["configuration"] = json!(mode);
            }
        }
    }
    // Earlier transformations can shift a byte position in an otherwise
    // identical file. Bind replay to the actual old and new bytes, in order,
    // for every provider and call site, including re-export-only modules.
    let sites = changes
        .iter()
        .map(|change| {
            let mut site = vec![&change["file"], &change["operation"], &change["before"], &change["after"]];
            if let Some(mode) = change.get("configuration") {
                site.push(mode);
            }
            json!(site)
        })
        .collect::<Vec<_>>();
    crate::save_json(&stage.join("boolean-sites.json"), &json!(sites))?;
    if changes.is_empty() {
        return Ok(None);
    }
    Ok(Some(json!({"rule":"boolean trait constants","classification":"experimental","sites":changes,
        "families":families,"missing_test_dependencies":scope.missing,
        "limit": if values::present(&families) {"Newtype constants require a concrete true or false argument. Their implementations forward through a hidden trait. Each consumer requires a Rust recheck."} else {"Concrete boolean owners, direct static calls, standard Option and Result mapping operations, and literal flags on resolved unsigned defaults. Each consumer requires a Rust recheck."}})))
}

// Reopened application reports do not carry Rust metadata files. Replay
// this rule on fresh copies of the full Cargo inputs, in dependency order.
// The result must describe exactly the families in the published package.
pub fn replay(
    root: &Path,
    name: &str,
    p: &Package,
    label: &str,
    labels: &BTreeMap<String, String>,
    resolver: &Resolver<'_>,
) -> Result<()> {
    let manifest = root.join(label.trim_start_matches("//")).join("boolean.json");
    if manifest.with_file_name("dispatch.json").try_exists()?
        || manifest.with_file_name(crate::scalar_values::MANIFEST).try_exists()?
        || manifest.with_file_name(crate::array_projection::MANIFEST).try_exists()?
        || manifest.with_file_name("packed.json").try_exists()?
        || manifest.with_file_name("slice_output.json").try_exists()?
        || manifest.with_file_name("records.json").try_exists()?
        || manifest.with_file_name("byte_strings.json").try_exists()?
    {
        // A normal generation also checks locations, concrete calls, test
        // modes and shared support. Do not use an approximate reconstruction
        // when the application selected only part of a dispatch provider.
        let (rebuilt, _) = crate::emit::generate(root, name, p, labels, resolver)?;
        ensure!(rebuilt == label, "dispatch replay differs from captured application package {name}");
        return Ok(());
    }
    crate::emit::replay_derives(name, p, resolver)?;
    if !manifest.try_exists()? {
        return Ok(());
    }
    let id = &crate::graph::ident(name);
    let sites = manifest.with_file_name("boolean-sites.json");
    ensure!(sites.is_file(), "missing selector sites for {id}, regenerate the application reach report");
    let scratch = tempfile::tempdir()?;
    let projected = crate::resources::snapshot(p, &scratch.path().join("src"))?;
    let src = &projected.src;
    apply(root, src, id, p, labels, resolver, None)?;
    crate::resources::verify(&projected)?;
    for name in ["boolean.json", "boolean-sites.json"] {
        ensure!(
            fs::read(manifest.with_file_name(name)).with_context(|| format!("reading {name} for {id}"))?
                == fs::read(src.parent().unwrap().join(name))
                    .with_context(|| format!("checking regenerated {name} for {id}"))?,
            "boolean metadata or rewrite differs for {id}: {name}"
        );
    }
    Ok(())
}

pub fn client<'a>(
    root: &Path,
    src: &Path,
    labels: impl Iterator<Item = &'a str>,
    externs: &[String],
    search: &str,
    r: &Resolver<'_>,
) -> Result<Option<Value>> {
    let imported = load(root, labels)?;
    if imported.is_empty() {
        return Ok(None);
    }
    let path = src.join("main.rs");
    let facts = r.client_boolean(externs, search, &path, false)?;
    let (map, edits) = plan(src, &facts, &imported)?;
    let sites = edits.write(src, &map)?;
    if !sites.is_empty() {
        crate::script::check_locations(src)?;
    }
    r.check_boolean_client(externs, search, &path)?;
    if values::present(&map) {
        values::check(&facts, &r.client_boolean(externs, search, &path, true)?, &map)?;
    }
    Ok(Some(json!({"sites":sites,"families":map})))
}

#[cfg(test)]
mod tests;
