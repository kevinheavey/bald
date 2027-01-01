//! A public delegate is usable only through the exact dependency that
//! emitted it. Match before dispatch, re-resolve after dispatch, and
//! compare the complete caller MIR on both sides of the rename.
use super::*;
use crate::{forward, graph, support};
use std::collections::BTreeSet;

pub(crate) fn needs_metadata(src: &Path) -> Result<bool> {
    let dir = src.parent().context("missing delegate metadata stage")?;
    for kind in DELEGATES {
        if dir.join(kind.declarations()).try_exists()? || dir.join(kind.uses()).try_exists()? {
            return Ok(true);
        }
    }
    Ok(false)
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

fn providers(
    kind: Delegate,
    root: &Path,
    p: &Package,
    labels: &BTreeMap<String, String>,
    r: &Resolver<'_>,
) -> Result<Methods> {
    let mut out = BTreeMap::new();
    for dep in p.deps.difference(&p.test_deps) {
        let Some(label) = labels.get(dep) else { continue };
        let Some(relative) = label.strip_prefix("//bald_translated/") else { continue };
        if !root.join("bald_translated").join(relative).join(kind.declarations()).try_exists()? {
            continue;
        }
        let id = graph::ident(dep);
        let folder = support::checked_package(root, label, &id)?;
        let provider = r.identity_provider(dep)?;
        let data: Value = serde_json::from_slice(&fs::read(folder.join(kind.declarations()))?)?;
        ensure!(
            data["unit"] == id
                && data["package_id"] == provider.package_id
                && data["features"] == json!(provider.features),
            "wrong delegate supplier"
        );
        for method in data["methods"].as_array().context("missing delegate methods")? {
            let hash = method["identity"].as_str().context("missing delegate method identity")?;
            let generated = kind.alias(hash)?;
            let name = method["source"].as_str().context("missing delegate method name")?;
            ensure!(
                !name.is_empty() && !name.contains([',', '|']) && method["generated"] == generated,
                "invalid delegate alias"
            );
            let entry = Method { unit: id.clone(), name: name.into(), generated, label: label.clone() };
            ensure!(out.insert(hash.to_owned(), entry).is_none(), "ambiguous delegate provider");
        }
    }
    Ok(out)
}
fn inventory(kind: Delegate, src: &Path, rows: &str, methods: &Methods) -> Result<Uses> {
    let mut sites = Uses::new();
    for row in rows.lines().filter_map(|l| l.strip_prefix(kind.calls())) {
        let fields = row.split('\t').collect::<Vec<_>>();
        let [site, context, owner, unit, hash, name] = fields.as_slice() else {
            bail!("bad downstream delegate record")
        };
        let Some(method) = methods.get(*hash) else { continue };
        let (file, pos) = at(src, site)?;
        ensure!(
            *unit == method.unit
                && *name == method.name
                && at(src, context)?.0 == file
                && owner.starts_with("::")
                && !owner.contains([',', '|']),
            "invalid downstream delegate method"
        );
        let record = Use {
            file,
            at: pos,
            owner: owner.to_string(),
            unit: unit.to_string(),
            hash: hash.to_string(),
            name: name.to_string(),
        };
        if !sites.insert(record) {
            match kind {
                Delegate::TextKey => bail!("duplicate downstream key call"),
                Delegate::ByteSink => bail!("duplicate downstream byte sink call"),
            }
        }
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

impl Delegate {
    fn calls(self) -> &'static str {
        match self {
            Self::TextKey => "key_call\t",
            Self::ByteSink => "sink_call\t",
        }
    }
}
pub(crate) struct Planned {
    kind: Delegate,
    methods: Methods,
    expected: String,
}
pub(crate) fn prepare(
    kind: Delegate,
    root: &Path,
    src: &Path,
    p: &Package,
    labels: &BTreeMap<String, String>,
    r: &Resolver<'_>,
    rows: &str,
) -> Result<Option<Planned>> {
    if !rows.lines().any(|l| l.starts_with(kind.calls())) {
        return Ok(None);
    }
    let methods = providers(kind, root, p, labels, r)?;
    let initial = inventory(kind, src, rows, &methods)?;
    if initial.is_empty() {
        return Ok(None);
    }
    let expected = callers(&initial, &methods);
    let used = initial.iter().map(|k| (&k.hash, &methods[&k.hash])).collect::<BTreeMap<_, _>>();
    let suppliers = used
        .iter()
        .map(|(hash, m)| json!({"unit":m.unit,"label":m.label,"identity":hash,"generated":m.generated}))
        .collect::<Vec<_>>();
    let dir = src.parent().context("missing delegate client stage")?;
    crate::save_json(&dir.join(kind.uses()), &json!({"suppliers":suppliers}))?;
    Ok(Some(Planned { kind, methods, expected }))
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
        ensure!(dispatch.report["missing_test_dependencies"] == json!([]), "imported calls require the test graph");
        let inventory_for = |test| inventory(self.kind, src, &r.discover_mode(id, p, src, test)?, methods);
        let sites = inventory_for(false)?;
        let tests = inventory_for(true)?;
        let owners = callers(&sites, methods);
        ensure!(
            owners == self.expected && sites.is_subset(&tests),
            "delegate calls changed in the translated or test graph"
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
            ensure!(!text.contains(name), "delegate name already present in client");
            let changes = edits.entry(file).or_insert_with(source::Changes::default);
            match self.kind {
                Delegate::TextKey => macro_sites += usize::from(changes.imported(text, site.at, &site.name, name)?),
                Delegate::ByteSink => changes.byte_sink(text, site.at, &site.name, name)?,
            }
            // Uses are sorted by file and original byte offset. Account
            // for earlier name length changes, even outside a macro.
            let path = file.strip_prefix(src)?.to_owned();
            let (start, new) = cursors.entry(file).or_default();
            let next = *new + site.at.checked_sub(*start).context("overlapping delegate call names")?;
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
                "downstream delegate caller MIR changed in test={}",
                i == 1
            );
        }
        let support = src.parent().context("missing delegate caller stage")?.join(forward::MANIFEST).try_exists()?;
        let after = r.check_forward(id, p, src, &TestScope::default(), support)?;
        dispatch.recheck(p, src, &after)?;
        if self.kind == Delegate::ByteSink {
            return Ok(json!({"rule":"imported byte sink calls","classification":"experimental","sites":calls,
                "tracked_references":dispatch.report["tracked_references"],"checked":["library","test"],
                "evidence":"Rustc resolves each concrete function beside its generic original. Restoring only the callee and its [u8] substitution must reproduce the complete caller MIR, including closure bodies and promotions.",
                "limit":"Only direct qualified calls with an inferred mutable byte slice. No macros, function items, manual substitutions or test-only calls."}));
        }
        Ok(json!({"rule":"imported string key calls","classification":"experimental","sites":calls,
            "checked_macro_sites":macro_sites,"tracked_references":dispatch.report["tracked_references"],"checked":["library","test"],
            "evidence":"Rustc resolves the new method in the original inherent impl. Only those method names can change in the caller MIR and promotions. Macro inputs also require exactly one occurrence and matching expanded Rust outside the renamed tokens in both builds.",
            "limit":"Direct calls through a checked dependency with a str type argument. No function items, macro-generated names, trait methods or test-only calls."}))
    }
}
