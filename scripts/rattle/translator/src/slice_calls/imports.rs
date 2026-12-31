//! A public key helper is usable only through the exact dependency that
//! emitted it. Match before dispatch, re-resolve after dispatch, and
//! compare the complete caller MIR on both sides of the rename.
use super::*;
use crate::{forward, graph, support};
use std::collections::BTreeSet;

const MANIFEST: &str = "key_calls.json";
pub(crate) fn needs_metadata(src: &Path) -> Result<bool> {
    let dir = src.parent().context("missing key metadata stage")?;
    Ok(dir.join(exports::MANIFEST).try_exists()? || dir.join(MANIFEST).try_exists()?)
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Use {
    file: PathBuf,
    at: usize,
    owner: String,
    unit: String,
    hash: String,
    name: String,
}
type Uses = BTreeSet<Use>;

#[derive(PartialEq, Eq)]
struct Method {
    unit: String,
    name: String,
    generated: String,
    label: String,
}
type Methods = BTreeMap<String, Method>;

fn providers(root: &Path, p: &Package, labels: &BTreeMap<String, String>, r: &Resolver<'_>) -> Result<Methods> {
    let mut out = BTreeMap::new();
    for dep in p.deps.difference(&p.test_deps) {
        let Some(label) = labels.get(dep) else { continue };
        let Some(relative) = label.strip_prefix("//bald_translated/") else { continue };
        if !root.join("bald_translated").join(relative).join(exports::MANIFEST).try_exists()? {
            continue;
        }
        let id = graph::ident(dep);
        let folder = support::checked_package(root, label, &id)?;
        let provider = r.identity_provider(dep)?;
        let data: Value = serde_json::from_slice(&fs::read(folder.join(exports::MANIFEST))?)?;
        ensure!(
            data["unit"] == id
                && data["package_id"] == provider.package_id
                && data["features"] == json!(provider.features),
            "wrong key delegate supplier"
        );
        for method in data["methods"].as_array().context("missing key methods")? {
            let hash = method["identity"].as_str().context("missing key method identity")?;
            let generated = exports::alias(hash)?;
            let name = method["source"].as_str().context("missing key method name")?;
            ensure!(
                !name.is_empty() && !name.contains([',', '|']) && method["generated"] == generated,
                "invalid key alias"
            );
            let entry = Method { unit: id.clone(), name: name.into(), generated, label: label.clone() };
            ensure!(out.insert(hash.to_owned(), entry).is_none(), "ambiguous key provider");
        }
    }
    Ok(out)
}
fn inventory(src: &Path, rows: &str, methods: &Methods) -> Result<Uses> {
    let mut sites = Uses::new();
    for row in rows.lines().filter_map(|l| l.strip_prefix("key_call\t")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        let [site, context, owner, unit, hash, name] = fields.as_slice() else { bail!("bad downstream key record") };
        let Some(method) = methods.get(*hash) else { continue };
        let (file, pos) = at(src, site)?;
        ensure!(
            *unit == method.unit
                && *name == method.name
                && at(src, context)?.0 == file
                && owner.starts_with("::")
                && !owner.contains([',', '|']),
            "invalid downstream key method"
        );
        let record = Use {
            file,
            at: pos,
            owner: owner.to_string(),
            unit: unit.to_string(),
            hash: hash.to_string(),
            name: name.to_string(),
        };
        ensure!(sites.insert(record), "duplicate downstream key call");
    }
    Ok(sites)
}
fn callers(uses: &Uses, methods: &Methods) -> String {
    let mut map = BTreeMap::<_, Vec<_>>::new();
    for site in uses {
        map.entry(&site.owner).or_default().push(methods[&site.hash].generated.as_str());
    }
    map.into_iter()
        .map(|(owner, mut names)| {
            names.sort_unstable();
            format!("{owner},{}", names.join(","))
        })
        .collect::<Vec<_>>()
        .join("|")
}

pub(crate) struct Planned {
    methods: Methods,
    expected: String,
}
pub(crate) fn prepare(
    root: &Path,
    src: &Path,
    p: &Package,
    labels: &BTreeMap<String, String>,
    r: &Resolver<'_>,
    rows: &str,
) -> Result<Option<Planned>> {
    if !rows.lines().any(|l| l.starts_with("key_call\t")) {
        return Ok(None);
    }
    let methods = providers(root, p, labels, r)?;
    let initial = inventory(src, rows, &methods)?;
    if initial.is_empty() {
        return Ok(None);
    }
    let expected = callers(&initial, &methods);
    let used = initial.iter().map(|k| (&k.hash, &methods[&k.hash])).collect::<BTreeMap<_, _>>();
    let suppliers = used
        .iter()
        .map(|(hash, m)| json!({"unit":m.unit,"label":m.label,"identity":hash,"generated":m.generated}))
        .collect::<Vec<_>>();
    let dir = src.parent().context("missing key client stage")?;
    crate::save_json(&dir.join(MANIFEST), &json!({"suppliers":suppliers}))?;
    Ok(Some(Planned { methods, expected }))
}

impl Planned {
    pub(crate) fn apply(
        self,
        src: &Path,
        id: &str,
        p: &Package,
        r: &Resolver<'_>,
        dispatch: &forward::Applied,
    ) -> Result<Value> {
        let methods = &self.methods;
        ensure!(dispatch.report["missing_test_dependencies"] == json!([]), "text key methods require the test graph");
        let inventory_for = |test| inventory(src, &r.discover_mode(id, p, src, test)?, methods);
        let sites = inventory_for(false)?;
        let tests = inventory_for(true)?;
        let owners = callers(&sites, methods);
        ensure!(
            owners == self.expected && sites.is_subset(&tests),
            "key dispatch changed in the translated or test graph"
        );
        let mut edits = BTreeMap::new();
        let mut texts = BTreeMap::new();
        let mut calls = Vec::new();
        let mut copies = BTreeSet::new();
        let mut macro_sites = 0;
        let mut original = Vec::new();
        let mut generated = Vec::new();
        let mut cursors = BTreeMap::<_, (usize, usize)>::new();
        for site in &sites {
            let file = &site.file;
            let target = &methods[&site.hash];
            let name = &target.generated;
            if !texts.contains_key(file) {
                texts.insert(file.clone(), fs::read_to_string(file)?);
            }
            let text = &texts[file];
            ensure!(!text.contains(name), "key method name already present in client");
            let passed =
                edits.entry(file).or_insert_with(source::Changes::default).imported(text, site.at, &site.name, name)?;
            macro_sites += usize::from(passed);
            // Uses are sorted by file and original byte offset. Account
            // for earlier name length changes, even outside a macro.
            let path = file.strip_prefix(src)?.to_owned();
            let (start, new) = cursors.entry(file).or_default();
            let next = *new + site.at.checked_sub(*start).context("overlapping key call names")?;
            *start = site.at + site.name.len();
            *new = next + name.len();
            original.push((path.clone(), site.at, *start));
            generated.push((path, next, *new));
            copies.insert(format!("import,{name},{},{}", site.hash, site.name));
            calls.push(json!({"file":file.strip_prefix(src)?,"byte":site.at,"owner":site.owner,"provider":target.unit,
                "label":target.label,"source":site.name,"identity":site.hash,"generated":name}));
        }
        let mut before = vec![];
        let mut expanded = Vec::new();
        for test in [false, true] {
            if macro_sites > 0 {
                expanded.push(r.method_expansion(id, p, src, test, &original)?);
            }
            before.push(r.slice_calls(id, p, src, test, "", &owners)?);
        }
        for (file, changes) in edits {
            changes.write(file, &texts[file])?;
        }
        for (i, old) in expanded.iter().enumerate() {
            ensure!(
                r.method_expansion(id, p, src, i == 1, &generated)? == *old,
                "key method rename changed expanded syntax outside the callee in test={}",
                i == 1
            );
        }
        let spec = copies.into_iter().collect::<Vec<_>>().join("|");
        for (i, old) in before.iter().enumerate() {
            ensure!(
                r.slice_calls(id, p, src, i == 1, &spec, &owners)? == *old,
                "downstream key caller MIR changed in test={}",
                i == 1
            );
        }
        let support = src.parent().context("missing key caller stage")?.join(forward::MANIFEST).try_exists()?;
        let after = r.check_forward(id, p, src, &TestScope::default(), support)?;
        dispatch.recheck(p, src, &after)?;
        Ok(json!({"rule":"imported string key calls","classification":"experimental","sites":calls,
            "checked_macro_sites":macro_sites,"tracked_references":dispatch.report["tracked_references"],"checked":["library","test"],
            "evidence":"Rustc resolves the new method in the original inherent impl. Only those method names can change in the caller MIR and promotions. Macro inputs also require exactly one occurrence and matching expanded Rust outside the renamed tokens in both builds.",
            "limit":"Direct calls through a checked dependency with a str type argument. No function items, macro-generated names, trait methods or test-only calls."}))
    }
}
