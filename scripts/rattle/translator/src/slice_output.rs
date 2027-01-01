//! Lower slice-valued Index/IndexMut together with the closed set of
//! callers. Rattle cannot put a slice in Index::Output. Keep each method
//! body and apply an explicit dereference to its returned reference.
mod edit;
mod element;
mod expansions;
mod generic;
#[cfg(test)]
mod tests;
mod verify;

use crate::{
    graph::Package,
    resolve::{Layer, Resolver},
    storage::at,
    test_scope::TestScope,
};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

const MANIFEST: &str = "slice_output.json";
const PREFIX: &str = "__bald_row_";

// Only this exact generated file has inherited tracking on empty trait
// declarations. No user code or source-observing expression can enter it.
pub(crate) fn element_traits(src: &Path, path: &Path, text: &str) -> bool {
    text == element::SOURCE && path == src.join(element::FILE)
}
type Owners = BTreeSet<String>;
type Impl = (String, String);
type Position = (PathBuf, usize);
type Site = (PathBuf, usize, usize);
// Function header line, MIR local, owner, operation and argument role.
type Operand = (usize, String, String, String, u8);

fn manifest(root: &Path, label: &str) -> PathBuf {
    root.join(label.trim_start_matches("//")).join(MANIFEST)
}

pub fn candidate(root: &Path, p: &Package, labels: &BTreeMap<String, String>, facts: &str) -> Result<bool> {
    if facts.lines().any(|s| s == "slice_output_candidate") {
        return Ok(true);
    }
    for d in &p.deps {
        if manifest(root, &labels[d]).try_exists()? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn imported<'a>(root: &Path, labels: impl Iterator<Item = &'a str>) -> Result<Owners> {
    let mut all = Owners::new();
    for label in labels {
        let path = manifest(root, label);
        if path.try_exists()? {
            let names: Owners = serde_json::from_slice(&fs::read(path)?)?;
            ensure!(!names.is_empty(), "empty slice output manifest");
            all.extend(names);
        }
    }
    Ok(all)
}

fn site(src: &Path, lo: &str, hi: &str) -> Result<Site> {
    let (file, a) = at(src, lo).context("expanded slice indexing")?;
    let (other, b) = at(src, hi)?;
    ensure!(file == other && a < b, "invalid slice indexing span");
    Ok((file, a, b))
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Target {
    key: String,
    method: String,
    receiver: String,
    selector: String,
}

#[derive(Default)]
struct Scan {
    owners: Owners,
    declarations: BTreeMap<Impl, Position>,
    elements: BTreeMap<Impl, element::Element>,
    delegated: BTreeSet<Impl>,
    slice_predicates: BTreeMap<Impl, Site>,
    bounds: BTreeSet<Site>,
    accessors: BTreeSet<String>,
    hashes: BTreeMap<Impl, String>,
    calls: BTreeMap<Site, Target>,
    callees: BTreeMap<Target, String>,
    ordinary: BTreeSet<Site>,
    assertions: BTreeMap<Site, String>,
    messages: BTreeMap<Site, String>,
    dead: BTreeMap<Operand, usize>,
    mir: String,
}

impl Scan {
    fn parse(src: &Path, incoming: &Owners, raw: &str, after: bool) -> Result<Self> {
        let (inventory, mir) = raw.split_once("slice-output-complete\n").context("missing slice output inventory")?;
        ensure!(!mir.is_empty(), "missing slice output MIR");
        let rows = inventory.lines().map(|l| l.split('\t').collect::<Vec<_>>()).collect::<Vec<_>>();
        let mut scan = Self { owners: incoming.clone(), mir: mir.into(), ..Default::default() };
        for row in &rows {
            if let ["impl", k, "index", ..] = row.as_slice() {
                ensure!(!after && scan.owners.insert((*k).into()), "ambiguous slice output impl {k}");
            }
            if let ["element", k, "index", _, "false", ..] = row.as_slice() {
                ensure!(!after && scan.owners.insert((*k).into()), "ambiguous slice element impl {k}");
            }
        }
        for row in rows {
            match row.as_slice() {
                ["expanded-item", _, _, _]
                | ["expanded-impl", _, _, _, _, _, _]
                | ["expanded-bracket", _, _, _, _]
                | ["impl-identity", _, _, _, _] => (),
                ["element", k, op, valid, rewritten, a, b, origin, hash, header] => {
                    ensure!(
                        element::owner(k)
                            && *valid == "true"
                            && *rewritten == after.to_string()
                            && scan.owners.contains(*k),
                        "unsupported slice element impl {k}::{op}"
                    );
                    let key = ((*k).into(), (*op).into());
                    let site = site(src, a, b)?;
                    let origin = if *origin == "direct" {
                        None
                    } else {
                        let (file, pos) = at(src, origin)?;
                        ensure!(file == site.0, "element macro in another file");
                        Some(pos)
                    };
                    let entry = element::Element { site, origin, header: (*header).into() };
                    ensure!(scan.elements.insert(key.clone(), entry).is_none(), "duplicate slice element impl");
                    scan.hashes.insert(key, (*hash).into());
                }
                ["impl", k, op, valid, place, hash] => {
                    if !scan.owners.contains(*k) {
                        continue;
                    }
                    ensure!(
                        !after && *valid == "true" && !incoming.contains(*k),
                        "unsupported slice output impl {k}::{op}"
                    );
                    let key = ((*k).into(), (*op).into());
                    ensure!(
                        scan.declarations.insert(key.clone(), at(src, place)?).is_none(),
                        "duplicate slice output impl"
                    );
                    scan.hashes.insert(key, (*hash).into());
                }
                ["delegated", k, op] => {
                    if scan.owners.contains(*k) {
                        scan.delegated.insert(((*k).into(), (*op).into()));
                    }
                }
                ["slice_predicate", k, op, lo, hi] => {
                    if scan.owners.contains(*k) {
                        let key = ((*k).into(), (*op).into());
                        ensure!(
                            !after
                                && scan.delegated.contains(&key)
                                && scan.slice_predicates.insert(key, site(src, lo, hi)?).is_none(),
                            "ambiguous slice predicate"
                        );
                    }
                }
                ["dead-operand", k, op, role, body, local, line] => {
                    if scan.owners.contains(*k) {
                        let role = role.parse()?;
                        let operand = (body.parse()?, (*local).into(), (*k).into(), (*op).into(), role);
                        ensure!(
                            role <= 2 && scan.dead.insert(operand, line.parse()?).is_none(),
                            "invalid slice operand"
                        );
                    }
                }
                ["slice_index", a, b] => {
                    scan.bounds.insert(site(src, a, b)?);
                }
                ["accessor", k, hash] => {
                    ensure!(after && scan.owners.contains(*k), "unknown slice accessor");
                    scan.accessors.insert((*hash).into());
                }
                ["explicit", k] => ensure!(!scan.owners.contains(*k), "explicit Index reference on {k}"),
                ["call", k, op, kind, valid, a, b, ty, selector, name] if scan.owners.contains(*k) => {
                    let expected = if after { "method" } else { "bracket" };
                    ensure!(
                        *kind == expected && *valid == "true" && name.contains(PREFIX) == after,
                        "unsupported slice output call {k}::{op}"
                    );
                    let place = site(src, a, b)?;
                    let target = Target {
                        key: (*k).into(),
                        method: (*op).into(),
                        receiver: (*ty).into(),
                        selector: (*selector).into(),
                    };
                    ensure!(scan.calls.insert(place, target.clone()).is_none(), "duplicate slice output call");
                    ensure!(
                        scan.callees.insert(target, name.to_string()).is_none_or(|old| old == *name),
                        "conflicting slice output callees"
                    );
                }
                ["plain", a, b] | ["call", _, _, "bracket", _, a, b, _, _, _] => {
                    if *a != "expanded" {
                        scan.ordinary.insert(site(src, a, b)?);
                    }
                }
                ["call", ..] => (),
                ["macro", a, b, name] => {
                    scan.assertions.insert(site(src, a, b)?, (*name).into());
                }
                ["assert", a, b, literal] if *a != "expanded" => {
                    ensure!(
                        scan.messages.insert(site(src, a, b)?, (*literal).into()).is_none(),
                        "ambiguous default assertion"
                    );
                }
                ["assert", "expanded", ..] => (),
                _ => bail!("invalid slice output inventory"),
            }
        }
        Ok(scan)
    }
}

// The dispatch check sees explicit calls to inherent methods where it
// previously saw only brackets. Only identities checked in this same
// compilation against the original qualified MIR can be set aside.
#[derive(Default)]
pub(crate) struct Verified {
    accessors: Vec<BTreeSet<String>>,
    declarations: BTreeMap<PathBuf, usize>,
    bounds: BTreeSet<Site>,
    generic: usize,
}

impl Verified {
    pub(crate) fn element_only(&self) -> bool {
        self.declarations.is_empty() && self.bounds.is_empty()
    }
    pub(crate) fn observations(&self, after: &[String]) -> Result<Vec<String>> {
        ensure!(after.len() == self.accessors.len(), "incomplete slice observation inventory");
        Ok(self
            .accessors
            .iter()
            .zip(after)
            .map(|(verified, text)| {
                let mut out = String::new();
                for line in text.lines() {
                    if (line.starts_with("tracked_reference\tmethod\t") || line.starts_with("concrete_tracked\t"))
                        && let Some((_, id)) = line.rsplit_once("\taccessor:")
                        && verified.contains(id)
                    {
                        continue;
                    }
                    out.push_str(line);
                    out.push('\n');
                }
                out
            })
            .collect())
    }
    pub(crate) fn mask_declarations(&self, path: &Path, text: &mut str) -> Result<()> {
        let prefix = "#[track_caller] pub fn __bald_row_index";
        let offsets = text.match_indices(prefix).map(|(i, _)| i).collect::<Vec<_>>();
        ensure!(
            offsets.len() == self.declarations.get(path).copied().unwrap_or(0),
            "unexpected synthesized index declarations"
        );
        for offset in offsets {
            text[offset..offset + "#[track_caller]".len()].make_ascii_uppercase();
        }
        Ok(())
    }
}

fn translate(
    src: &Path,
    incoming: &Owners,
    client: bool,
    read: impl Fn(bool, bool) -> Result<String>,
    imports: impl FnOnce() -> Result<Vec<Value>>,
) -> Result<(Owners, Value, Verified)> {
    let modes = if client { &[false][..] } else { &[false, true][..] };
    let (raw, expanded) = expansions::materialize(src, incoming, modes, &read)?;
    let mut before = raw.iter().map(|s| Scan::parse(src, incoming, s, false)).collect::<Result<Vec<_>>>()?;
    drop(raw);
    ensure!(!before[0].owners.is_empty(), "no active slice output impl");
    ensure!(
        !client || before[0].declarations.is_empty() && before[0].elements.is_empty(),
        "slice output client declarations need a library"
    );
    let messages = edit::preserve_messages(src, &before)?;
    if !messages.is_empty() {
        // Make the panic payload explicit in both the Rust control and the
        // emitted code. The text is the literal from the original expansion.
        let updated = modes
            .iter()
            .map(|&test| Scan::parse(src, incoming, &read(test, false)?, false))
            .collect::<Result<Vec<_>>>()?;
        for (a, b) in before.iter().zip(&updated) {
            ensure!(
                a.calls.values().eq(b.calls.values()) && a.callees == b.callees && a.hashes == b.hashes,
                "assertion adaptation changed slice access"
            );
        }
        before = updated;
    }
    let owners = before[0].owners.clone();
    let sites = edit::apply(src, &before)?;
    let removed = imports()?;
    let mut evidence = Vec::new();
    let mut verified = Verified { generic: before[0].delegated.len(), ..Default::default() };
    for (path, _) in before[0].declarations.values() {
        *verified.declarations.entry(path.clone()).or_default() += 1;
    }
    for (&test, old) in modes.iter().zip(&before) {
        let new = Scan::parse(src, &owners, &read(test, true)?, true)?;
        evidence.push(verify::compare(old, &new).with_context(|| format!("slice indexing (test={test})"))?);
        if !test {
            verified.bounds = new.bounds;
        } else {
            ensure!(new.bounds == verified.bounds, "index bounds changed in tests");
        }
        verified.accessors.push(new.accessors);
    }
    let report = json!({"rule":"slice-valued indexing","classification":"experimental",
        "owners":owners,"sites":sites,"expanded_impls":expanded,"assertions":messages,"imports":removed,"evidence":evidence,
        "element_impls":before[0].elements.len(),
        "expanded_element_impls":before[0].elements.values().filter(|row|row.origin.is_some()).count(),
        "element_calls":before.iter().map(|s|s.calls.values().filter(|t|element::owner(&t.key)).count()).collect::<Vec<_>>(),
        "verification":"Resolved Index and IndexMut calls and compared qualified Rust MIR, including cleanup and panic text.",
        "limit":"Closed library and client graph. Public Index bounds, explicit trait calls and opaque macros are unsupported."});
    Ok((owners, report, verified))
}

pub fn apply(
    root: &Path,
    src: &Path,
    id: &str,
    p: &Package,
    labels: &BTreeMap<String, String>,
    r: &Resolver<'_>,
    forwarded: Option<&crate::forward::Applied>,
) -> Result<(Value, Verified)> {
    let stage = src.parent().context("missing slice output stage")?;
    let locations = if forwarded.is_none() { crate::script::check_locations(src) } else { Ok(()) };
    let incoming = imported(root, p.deps.iter().map(|d| labels[d].as_str()))?;
    let read = |test, after| r.slice_output(id, p, src, test, after);
    let (tests, scope) = TestScope::inspect(id, p, r, || read(true, false))?;
    ensure!(tests.is_some(), "slice indexing requires both library and test configurations");
    let imports = if incoming.is_empty()
        && forwarded.is_none()
        && !stage.join("boolean.json").try_exists()?
        && !stage.join(crate::scalar_values::MANIFEST).try_exists()?
        && !stage.join(crate::array_projection::MANIFEST).try_exists()?
        && !stage.join("packed.json").try_exists()?
    {
        let mut files = Vec::new();
        crate::specialize::files(src, &mut files)?;
        Some(crate::import_cleanup::Inventory::capture(files.into_iter().collect(), id, p, src, r)?)
    } else {
        None
    };
    let (owners, mut report, verified) = translate(src, &incoming, false, read, || {
        if let Some(i) = imports { i.clean(id, p, src, r) } else { Ok(vec![]) }
    })?;
    let dispatch = r.check_overlay(Layer::SliceOutput, id, p, src, &scope)?;
    if let Some(earlier) = forwarded {
        earlier.recheck_slices(p, src, &dispatch, Some(&verified))?;
    }
    crate::save_json(&stage.join(MANIFEST), &json!(owners))?;
    if let Err(error) = locations {
        // A consumer can have an unrelated tracked declaration. Only
        // compare it when all accessors come from dependencies and the
        // final render cannot change the source again. The manifest
        // above selects the checked slice metadata for the staged pass.
        if incoming.is_empty() || owners != incoming || !verified.element_only() {
            return Err(error);
        }
        let count = crate::script::check_input_locations(src, id, p, r)?;
        report["tracked_references"] = json!(count);
    }
    Ok((report, verified))
}

// All Rust checks must finish before rendering the borrowed SliceIndex
// spelling. The only intervening edits allowed are fixed-width imports.
pub fn finish(src: &Path, verified: Verified, report: &mut Value) -> Result<()> {
    let targets = generic::render(src, &verified.bounds, verified.generic)?;
    if !targets.is_empty() {
        report["borrowed_accessors"] = json!({"count":verified.generic, "edits":targets,
            "verification":"The qualified MIR comparison covers Rust. The target uses borrowed SliceIndex with checked get and get_mut."});
    }
    Ok(())
}

pub fn client(
    root: &Path,
    src: &Path,
    libraries: &[(&str, &str)],
    externs: &[String],
    search: &str,
    r: &Resolver<'_>,
) -> Result<Option<(Value, Verified)>> {
    let owners = imported(root, libraries.iter().map(|(_, label)| *label))?;
    if owners.is_empty() {
        return Ok(None);
    }
    crate::script::check_locations(src)?;
    let (_, mut report, verified) =
        translate(src, &owners, true, |_, after| r.client_slice_output(externs, search, src, after), || Ok(vec![]))?;
    report["sha256"] = json!(crate::reports::digest(&src.join("main.rs"))?);
    Ok(Some((report, verified)))
}
