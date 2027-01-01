//! Preserve overrides of methods that are final in Rattle's standard
//! library. A companion trait carries the original dispatch through
//! generic calls. No blanket impl may overlap an optimized implementation.
pub(crate) mod defaults;
mod expansion;
mod extend;
mod lower;
mod native;
mod proofs;
#[cfg(test)]
mod tests;

use crate::{
    graph::{Package, ident},
    resolve::Resolver,
};
use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    ops::Range,
    path::{Path, PathBuf},
};
use syn::{spanned::Spanned, visit::Visit};

fn supported(family: &str, method: &str) -> bool {
    match family {
        "Iterator" => matches!(
            method,
            "fold" | "for_each" | "collect" | "partition" | "all" | "any" | "find" | "find_map" | "position"
        ),
        "DoubleEndedIterator" => matches!(method, "rfold" | "rfind"),
        "Clone" => method == "clone_from",
        "Write" | "IoWrite" => method == "write_fmt",
        "AsMut" => method == "as_mut",
        _ => false,
    }
}

fn companion(family: &str) -> String {
    if family == "AsMut" { "AsMutText".into() } else { format!("Forward{family}") }
}
fn site(root: &Path, s: &str) -> Result<(PathBuf, usize)> {
    let (file, n) = s.rsplit_once(':').with_context(|| format!("non-editable dispatch location {s}"))?;
    let p = Path::new(file);
    ensure!(
        p.is_file() && p.starts_with(root) && p.canonicalize()?.starts_with(root.canonicalize()?),
        "dispatch site outside source tree"
    );
    Ok((p.to_owned(), n.parse()?))
}
fn source(label: &str, root: &Path) -> PathBuf {
    root.join(label.trim_start_matches("//")).join("dispatch.json")
}

#[derive(Default, Deserialize, Serialize, PartialEq, Eq, Debug, Clone)]
struct Family {
    origin: String,
    implementations: BTreeMap<String, String>,
    types: BTreeMap<String, BTreeSet<String>>,
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    parameters: BTreeSet<String>,
}

impl Family {
    fn overrides(&self, owner: &str, method: &str) -> bool {
        self.types.get(owner).is_some_and(|methods| methods.contains(method))
    }
}

type Registry = BTreeMap<String, Family>;
#[derive(Default)]
struct Plan {
    families: Registry,
    test_only: BTreeSet<String>,
    via: BTreeMap<String, String>,
    files: BTreeMap<PathBuf, lower::File>,
    deferred: BTreeSet<String>,
}

fn provider(family: &str) -> &str {
    match family {
        "DoubleEndedIterator" => "Iterator",
        f => f,
    }
}

// Rust derives the inner iterator. Rattle exposes the same type as
// a second argument. Only the generated companion has this spelling.
const RUST_FLATTEN: &str =
    "impl<I: Iterator> ForwardIterator for core::iter::Flatten<I> where I::Item: IntoIterator {}\n";
const RATTLE_FLATTEN: &str =
    "impl<I,U> ForwardIterator for core::iter::Flatten<I,U> where core::iter::Flatten<I,U>: Iterator {}\n";

pub(crate) const NAME: &str = "rt_dispatch";
pub(crate) const MANIFEST: &str = "dispatch-dependency.json";

// Companion traits and their standard-library impls must come from a
// single crate. The user-specific impls stay next to the types they own.
pub(crate) fn support(rust: bool) -> String {
    [
        "extern crate alloc;\n",
        include_str!("forward/iter.rs.in"),
        if rust { RUST_FLATTEN } else { RATTLE_FLATTEN },
        include_str!("forward/io.rs.in"),
        include_str!("forward/clone.rs.in"),
        include_str!("forward/fmt.rs.in"),
        include_str!("forward/text.rs.in"),
    ]
    .concat()
}

pub(crate) fn dependency(root: &Path, package: &Path) -> Result<Option<String>> {
    crate::support::dependency(root, package, MANIFEST, NAME)
}

impl Plan {
    fn import(&mut self, name: &str, manifest: &Path) -> Result<()> {
        if !manifest.try_exists()? {
            return Ok(());
        }
        let dep: Registry = serde_json::from_slice(&fs::read(manifest)?)?;
        for (family, record) in dep {
            ensure!(
                matches!(family.as_str(), "Iterator" | "DoubleEndedIterator" | "Clone" | "Write" | "IoWrite" | "AsMut"),
                "unknown dispatch family"
            );
            ensure!(record.origin == NAME, "incompatible {family} override provider");
            let f = self
                .families
                .entry(family.clone())
                .or_insert_with(|| Family { origin: NAME.into(), ..Default::default() });
            for (key, method) in record.implementations {
                ensure!(
                    f.implementations.insert(key, method.clone()).is_none_or(|old| old == method),
                    "conflicting override identity for {family}"
                );
            }
            for (ty, methods) in record.types {
                f.types.entry(ty).or_default().extend(methods);
            }
            f.parameters.extend(record.parameters);
            self.via.insert(provider(&family).into(), name.to_owned());
        }
        Ok(())
    }

    fn declare(&mut self, root: &Path, facts: &str) -> Result<()> {
        for line in facts.lines().filter(|l| l.starts_with("forward_impl\t")) {
            let row = line.split('\t').collect::<Vec<_>>();
            let [_, _, at, owner, t, m, def] = row.as_slice() else { bail!("invalid override declaration") };
            if !supported(t, m) {
                continue;
            }
            ensure!(*owner != "other", "expected an override on a nominal type or a reference to one");
            let (file, n) = site(root, at)?;
            let old = self.files.entry(file).or_default().declarations.insert(n, ((*t).to_owned(), (*m).to_owned()));
            ensure!(old.is_none_or(|(a, b)| a == *t && b == *m), "inconsistent method in test mode");
            let f = self
                .families
                .entry((*t).to_owned())
                .or_insert_with(|| Family { origin: NAME.into(), ..Default::default() });
            f.types.entry((*owner).to_owned()).or_default().insert((*m).to_owned());
            f.implementations.insert((*def).to_owned(), (*m).to_owned());
        }
        Ok(())
    }

    // Expanding an impl in place can change the compiler's anonymous
    // impl indices. Clients are checked against the untouched Cargo
    // dependency. Export *its* ids, never those of a materialized macro.
    fn export_ids(&mut self, before: &str, after: &str) -> Result<()> {
        type Inventory<'a> = BTreeMap<(&'a str, &'a str, &'a str), BTreeSet<&'a str>>;
        fn keys(text: &str) -> Result<Inventory<'_>> {
            let mut map = BTreeMap::<_, BTreeSet<_>>::new();
            for s in text.lines().filter(|s| s.starts_with("forward_impl\t")) {
                let row = s.split('\t').collect::<Vec<_>>();
                let [_, _, _, owner, t, m, def] = row.as_slice() else { bail!("invalid method identity") };
                if supported(t, m) {
                    map.entry((*owner, *t, *m)).or_default().insert(*def);
                }
            }
            Ok(map)
        }
        let a = keys(before)?;
        let b = keys(after)?;
        ensure!(a.keys().eq(b.keys()), "method inventory changed during materialization");
        for (&(_, t, m), ids) in &b {
            let family = self.families.get_mut(t).context("missing provider")?;
            for d in ids {
                ensure!(family.implementations.remove(*d).as_deref() == Some(m), "missing local override");
            }
        }
        for (k, ids) in a {
            let (_, t, m) = k;
            ensure!(ids.len() == b[&k].len(), "changed override count");
            let family = self.families.get_mut(t).context("missing provider")?;
            for d in ids {
                ensure!(family.implementations.insert(d.to_owned(), m.to_owned()).is_none(), "duplicate override");
            }
        }
        Ok(())
    }

    fn adapters(&mut self, root: &Path, facts: &str, bindings: &BTreeMap<&str, BTreeSet<&str>>) -> Result<()> {
        let Some(family) = self.families.get("Iterator") else { return Ok(()) };
        let mut count = BTreeMap::new();
        let mut maps = BTreeMap::<_, Vec<_>>::new();
        let mut tallies = BTreeMap::<_, Vec<_>>::new();
        for line in facts.lines() {
            if let Some((at, _)) = line.strip_prefix("forward_binding\t").and_then(|r| r.split_once('\t')) {
                *count.entry(at).or_insert(0usize) += 1;
            }
            if let Some((at, rest)) = line.strip_prefix("forward_maps\t").and_then(|r| r.split_once('\t')) {
                maps.entry(at).or_default().push(rest);
            }
            if let Some((at, rest)) = line.strip_prefix("forward_count\t").and_then(|r| r.split_once('\t')) {
                tallies.entry(at).or_default().push(rest);
            }
        }
        for (at, rows) in tallies {
            let mut targets = BTreeSet::new();
            let mut selected = 0;
            for row in &rows {
                let fields = row.split('\t').collect::<Vec<_>>();
                let [fold, checked, assertion] = fields.as_slice() else { bail!("invalid count dispatch") };
                if family.implementations.get(*fold).is_some_and(|m| m == "fold") {
                    selected += 1;
                    targets.insert((*checked, *assertion));
                }
            }
            if selected == 0 {
                continue;
            }
            ensure!(
                count.get(at) == Some(&selected)
                    && targets.len() == 1
                    && bindings.get(at).is_some_and(|s| s.len() == 1),
                "ambiguous count dispatch at {at}"
            );
            let (file, n) = site(root, at)?;
            let &(checked, assertion) = targets.first().unwrap();
            let assertion = if assertion == "-" {
                None
            } else {
                let (path, start) = site(root, assertion)?;
                ensure!(file == path, "count in a different assertion source");
                Some(start)
            };
            self.files.entry(file).or_default().counts.insert(n, lower::Count { checked: checked.parse()?, assertion });
        }
        for (at, occurrences) in maps {
            for row in &occurrences {
                let fields = row.split('\t').collect::<Vec<_>>();
                let [method, base, total, checked, steps @ ..] = fields.as_slice() else { bail!("invalid map chain") };
                if !family.overrides(base, "fold") {
                    continue;
                }
                ensure!(
                    count.get(at) == Some(&occurrences.len()) && occurrences.iter().all(|r| r == row),
                    "ambiguous map chain at {at}"
                );
                let (file, position) = site(root, at)?;
                let mut offsets = Vec::new();
                for &step in steps {
                    let (path, n) = site(root, step)?;
                    ensure!(
                        path == file
                            && bindings.get(step).is_some_and(|s| s.len() == 1)
                            && count.get(step) == Some(&occurrences.len()),
                        "ambiguous map step at {step}"
                    );
                    offsets.push(n);
                }
                ensure!(!offsets.is_empty() && bindings.get(at).is_some_and(|s| s.len() == 1), "unresolved map chain");
                let sum = match (*method, *total) {
                    ("fold", "-") => None,
                    ("sum", ty)
                        if matches!(
                            ty,
                            "u8" | "u16"
                                | "u32"
                                | "u64"
                                | "u128"
                                | "usize"
                                | "i8"
                                | "i16"
                                | "i32"
                                | "i64"
                                | "i128"
                                | "isize"
                        ) =>
                    {
                        Some(ty.to_owned())
                    }
                    _ => bail!("unsupported mapped reduction at {at}"),
                };
                let chain = lower::Mapped { offsets, sum, checked: checked.parse()? };
                let previous = self.files.entry(file).or_default().maps.insert(position, chain.clone());
                ensure!(previous.is_none_or(|p| p == chain), "map dispatch changed");
            }
        }
        Ok(())
    }

    fn uses(&mut self, root: &Path, facts: &str) -> Result<()> {
        let mut bindings = BTreeMap::<&str, BTreeSet<&str>>::new();
        // A test harness and the ordinary library can assign different
        // DefPathHashes to the same source parameter. Resolve the binding
        // within the compilation that supplied this use.
        let mut formal = BTreeMap::<(bool, &str), BTreeSet<&str>>::new();
        let mut edges = BTreeMap::<&str, BTreeSet<(&str, &str, &str)>>::new();
        let mut tests = false;
        for l in facts.lines() {
            tests |= l == "--tests--";
            if let Some((at, param)) = l.strip_prefix("forward_parameter\t").and_then(|r| r.split_once('\t')) {
                formal.entry((tests, at)).or_default().insert(param);
            }
            let edge = if let Some(instance) = l.strip_prefix("forward_impl_arg\t") {
                let (selected, row) = instance.split_once('\t').context("missing implementation substitution")?;
                // Only moved methods have the additional bounds. In
                // particular, calling clone must not require ForwardClone
                // merely because clone_from uses it on the same type.
                self.families
                    .iter()
                    .any(|(name, f)| name != "AsMut" && f.implementations.contains_key(selected))
                    .then_some(row)
            } else {
                l.strip_prefix("forward_arg\t")
            };
            if let Some(row) = edge {
                let fields = row.split('\t').collect::<Vec<_>>();
                let [from, to, slot, scope] = fields.as_slice() else { bail!("invalid forwarding parameter edge") };
                edges.entry(from).or_default().insert((to, slot, scope));
            }
            if let Some((at, def)) = l.strip_prefix("forward_binding\t").and_then(|r| r.split_once('\t')) {
                bindings.entry(at).or_default().insert(def);
            }
        }
        self.adapters(root, facts, &bindings)?;
        extend::plan(self, root, facts, &bindings)?;
        tests = false;
        for l in facts.lines() {
            tests |= l == "--tests--";
            if let ["forward_unknown", t, m, at] = l.split('\t').collect::<Vec<_>>().as_slice()
                && self.families.contains_key(*t)
                && supported(t, m)
            {
                bail!("unresolved {t}::{m} at {at}");
            }
            if let Some((at, _)) = l.strip_prefix("forward_text\t").and_then(|r| r.split_once('\t'))
                && self.families.contains_key("AsMut")
            {
                let (file, n) = site(root, at)?;
                self.files.entry(file).or_default().text.insert(n);
            }
            let Some(row) = l.strip_prefix("forward_use\t") else { continue };
            let row = row.split('\t').collect::<Vec<_>>();
            let [at, kind, t, m, recv, chosen, owner, callsite] = row.as_slice() else { bail!("invalid dispatch use") };
            let Some(f) = self.families.get(*t) else { continue };
            if !supported(t, m) || !f.implementations.values().any(|name| name == m) {
                continue;
            }
            let param = recv.strip_prefix("param:");
            let result = recv
                .strip_prefix("result:")
                .and_then(|s| s.split_once('|'))
                .filter(|(hidden, _)| f.overrides(hidden, m));
            let selected = f.implementations.get(*chosen);
            if selected.is_none() && param.is_none() && result.is_none() {
                ensure!(
                    !f.overrides(recv, m) || *chosen == "default",
                    "unidentified {t}::{m} implementation at {callsite}"
                );
                if *chosen == "bound" {
                    self.deferred.insert(format!("{t}::{m} on a projected or opaque receiver"));
                }
                continue;
            }
            ensure!(selected.is_none_or(|n| n == m), "method identity changed at {at}");
            ensure!(bindings.get(*at).is_some_and(|ids| ids.len() == 1), "ambiguous or expanded method call at {at}");
            let (path, n) = site(root, at)?;
            let file = self.files.entry(path.clone()).or_default();
            let call = lower::Call { family: (*t).into(), method: (*m).into(), kind: (*kind).into() };
            let prior = file.calls.insert(n, call.clone());
            ensure!(prior.is_none_or(|other| other == call), "dispatch differs by expansion or configuration");
            if let Some(p) = param
                && *t != "AsMut"
            {
                let (decl, at) = site(root, p)?;
                ensure!(decl == path, "generic dispatch through a different file");
                let scope = site(root, owner).ok().filter(|(f, _)| f == &path).map(|(_, n)| n);
                file.bounds.insert((at, scope, (*t).into()));
                if let Some(ids) = formal.get(&(tests, p)) {
                    ensure!(ids.len() == 1, "ambiguous dispatch parameter at {p}");
                    self.families.get_mut(*t).unwrap().parameters.insert(ids.first().unwrap().to_string());
                }
            }
            if let Some((_, position)) = result {
                let (file, offset) = site(root, position)?;
                self.files.entry(file).or_default().bounds.insert((offset, None, (*t).into()));
            }
        }
        for (family, info) in &mut self.families {
            let mut work = info.parameters.iter().cloned().collect::<Vec<_>>();
            while let Some(param) = work.pop() {
                let Some(uses) = edges.get(param.as_str()) else { continue };
                for &(to, slot, scope) in uses {
                    if scope == "result" && !matches!(family.as_str(), "Iterator" | "DoubleEndedIterator") {
                        continue;
                    }
                    let (path, n) = site(root, slot)?;
                    let owner = site(root, scope).ok().filter(|(file, _)| *file == path).map(|(_, n)| n);
                    self.files.entry(path).or_default().bounds.insert((n, owner, family.clone()));
                    if to != "-" && info.parameters.insert(to.into()) {
                        work.push(to.to_owned());
                    }
                }
            }
        }
        Ok(())
    }

    /// Do not rely on just HIR or output equivalence. A projection,
    /// vtable, adapter or opaque type may call a default even when every
    /// explicit source call has been rewritten. Look for those defaults
    /// in the concrete instances collected by rustc before MIR inlining.
    fn concrete(&self, facts: &str, original: bool) -> Result<BTreeMap<String, usize>> {
        let mut seen = BTreeMap::new();
        let mut missing = BTreeSet::new();
        ensure!(facts.lines().last() == Some("concrete-complete"), "incomplete concrete dispatch inventory");
        for row in facts.lines().filter_map(|l| l.strip_prefix("concrete_tracked\t")) {
            let (krate, name) = row.split_once('\t').context("invalid tracked dispatch")?;
            ensure!(
                !self
                    .families
                    .values()
                    .any(|f| f.types.keys().any(|ty| ty.split_once(':').is_some_and(|(k, _)| k == krate))),
                "tracked method {name} can observe a rewritten call location"
            );
        }
        for row in facts.lines().filter_map(|l| l.strip_prefix("concrete\t")) {
            let fields = row.splitn(6, '\t').collect::<Vec<_>>();
            let [kind, owner, t, method, def, recv] = fields.as_slice() else {
                bail!("invalid concrete dispatch record")
            };
            let key = if *kind == "forward" {
                let Some((family, _)) =
                    self.families.iter().find(|(f, r)| companion(f) == *t && r.types.contains_key(*owner))
                else {
                    continue;
                };
                let Some(name) = method.strip_prefix(if family == "IoWrite" { "__bald_io_" } else { "__bald_" }) else {
                    bail!("unexpected generated method")
                };
                // The standard count wrapper is an intermediate call.
                // Its inner fold must still be present in this inventory.
                if !original
                    && family == "Iterator"
                    && matches!(name, "count_checked" | "count_wrapping")
                    && def.split_once(':').is_some_and(|(krate, _)| krate == NAME)
                {
                    continue;
                }
                ensure!(!original && supported(family, name), "unknown forwarded method");
                format!("{owner} {family}::{name}")
            } else {
                let Some(f) = self.families.get(*t) else { continue };
                if !f.overrides(owner, method) {
                    continue;
                }
                if !original {
                    missing.insert(format!("unforwarded call to {t}::{method} on {recv} ({kind})"));
                    continue;
                }
                if !f.implementations.contains_key(*def) {
                    continue;
                }
                format!("{owner} {t}::{method}")
            };
            *seen.entry(key).or_default() += 1;
        }
        if !missing.is_empty() {
            let examples = missing.iter().take(12).cloned().collect::<Vec<_>>().join("\n");
            bail!("{examples}\nRefusing to use a default in place of an override ({} cases)", missing.len());
        }
        Ok(seen)
    }

    fn needs_support(&self) -> bool {
        self.families.keys().any(|k| !self.via.contains_key(provider(k)))
            || self.files.values().any(|f| !f.default_clones.is_empty())
    }

    fn module(&self) -> String {
        let mut code = String::from("\n#[doc(hidden)]\npub mod __bald_dispatch {\n");
        let groups = self.families.keys().map(|t| provider(t)).collect::<BTreeSet<_>>();
        for group in groups {
            let exports = match group {
                "Iterator" => "ForwardIterator, ForwardDoubleEndedIterator",
                "IoWrite" => "ForwardIoWrite",
                "Clone" => "ForwardClone",
                "Write" => "ForwardWrite",
                "AsMut" => "AsMutText, TextView",
                _ => unreachable!(),
            };
            if let Some(dep) = self.via.get(group) {
                code.push_str(&format!("pub use ::{dep}::__bald_dispatch::{{{exports}}};\n"));
            } else {
                if self.test_only.contains(group) {
                    code.push_str("#[cfg(test)]\n");
                }
                code.push_str(&format!("pub use ::{NAME}::{{{exports}}};\n"));
            }
        }
        if self.files.values().any(|f| !f.maps.is_empty()) {
            code.push_str(include_str!("forward/map.rs.in"));
        }
        if self.files.values().any(|f| !f.extended.roots.is_empty()) {
            if self.test_only.contains("Extend") {
                code.push_str("#[cfg(test)]\n");
            }
            code.push_str("pub(crate) mod extended {\nuse super::ForwardIterator;\n");
            code.push_str(include_str!("forward/map.rs.in"));
            code.push_str(include_str!("forward/extend.rs.in"));
            code.push_str("}\n");
        }
        code.push_str("}\n");
        code
    }

    fn change(&self, src: &Path, entry: &str) -> Result<Vec<Value>> {
        let mut changes = Vec::new();
        for (path, file) in &self.files {
            let input = fs::read_to_string(path)?;
            let output = file
                .rewrite(&input, &self.test_only)
                .with_context(|| format!("lowering methods in {}", path.display()))?;
            let rel = path.strip_prefix(src)?;
            changes.push(json!({"file":rel,"overrides":file.declarations,"calls":file.calls,"maps":file.maps,
                "counts":file.counts,"extended":file.extended,"text_bounds":file.text,"bounds":file.bounds,
                "default_clones":file.default_clones}));
            fs::write(path, output)?;
        }
        let root = src.join(entry);
        let mut input = fs::read_to_string(&root)?;
        ensure!(!input.contains("mod __bald_dispatch"), "reserved dispatch module");
        input.push_str(&self.module());
        fs::write(root, input)?;
        Ok(changes)
    }
}

pub(crate) struct Applied {
    pub report: Value,
    plan: Plan,
    checked: Vec<String>,
}

impl Applied {
    pub fn recheck(&self, p: &Package, src: &Path, after: &[String]) -> Result<()> {
        self.recheck_slices(p, src, after, None)
    }

    pub fn recheck_slices(
        &self,
        p: &Package,
        src: &Path,
        after: &[String],
        rows: Option<&crate::slice_output::Verified>,
    ) -> Result<()> {
        let before = &self.checked;
        let observed = rows.map(|v| v.observations(after)).transpose()?;
        let after = observed.as_deref().unwrap_or(after);
        let (tracked, unread) = crate::script::check_dispatch_locations(&p.src, src, before, after, None, rows)?;
        ensure!(
            self.report["unread_location_files"] == json!(unread),
            "changed unread sources during dispatch recheck"
        );
        let concrete = after.iter().map(|text| self.plan.concrete(text, false)).collect::<Result<Vec<_>>>()?;
        ensure!(
            self.report["concrete"] == json!(concrete) && self.report["tracked_references"] == tracked,
            "changed concrete dispatch or tracked references after a subsequent translation"
        );
        Ok(())
    }
}

pub(crate) fn apply(
    root: &Path,
    src: &Path,
    id: &str,
    p: &Package,
    labels: &BTreeMap<String, String>,
    resolver: &Resolver<'_>,
    discover: &str,
) -> Result<Option<Applied>> {
    let mut plan = Plan::default();
    for dep in p.deps.difference(&p.test_deps) {
        plan.import(&ident(dep), &source(&labels[dep], root))?;
    }
    let candidate = discover.lines().any(|l| {
        matches!(l.split('\t').collect::<Vec<_>>().as_slice(),
        ["forward_impl",_,_,_,t,m,_] if supported(t,m))
    });
    // A new public key method must be visible to consumers in this same
    // metadata layer. Preserve the original rmeta for pre-edit checks.
    let keys_only = !candidate && plan.families.is_empty() && !defaults::candidate(discover, resolver);
    if keys_only && !crate::slice_calls::imports::needs_metadata(src)? {
        return Ok(None);
    }
    ensure!(matches!(p.edition.as_str(), "2018" | "2021" | "2024"), "dispatch requires edition 2018 or newer");
    // Dev dependencies may be absent from the selected Cargo library
    // graph. First establish that the untouched test crate itself needs
    // one of those packages. Never suppress an error in generated code.
    let ordinary = resolver.forward(id, p, src, false)?;
    let (tests, scope) = crate::test_scope::TestScope::inspect(id, p, resolver, || resolver.forward(id, p, src, true))?;
    let absent = &scope.missing;
    let original = if let Some(test) = &tests { format!("{ordinary}\n--tests--\n{test}") } else { ordinary.clone() };
    let initial = resolver.before_forward(id, p, src, &scope)?;
    let exposed = expansion::expose(src, id, p, resolver, &original)?;
    let facts = if exposed != 0 {
        let plain = resolver.forward(id, p, src, false)?;
        if absent.is_empty() { format!("{plain}\n--tests--\n{}", resolver.forward(id, p, src, true)?) } else { plain }
    } else {
        original.clone()
    };
    plan.declare(src, &facts)?;
    plan.uses(src, &facts)?;
    defaults::supply(&mut plan, src, &facts, resolver)?;
    plan.export_ids(&original, &facts)?;
    let before = initial.iter().map(|text| plan.concrete(text, true)).collect::<Result<Vec<_>>>()?;
    if !plan.via.contains_key("IoWrite")
        && plan.families.contains_key("IoWrite")
        && !ordinary.lines().any(|l| l.starts_with("forward_impl\t") && l.contains("\tIoWrite\twrite_fmt\t"))
    {
        plan.test_only.insert("IoWrite".into());
    }
    let native = native::prepare(src, id, p, resolver, &facts, &plan)?;
    let files = if keys_only { vec![] } else { plan.change(src, "lib.rs")? };
    let after = resolver.check_forward(id, p, src, &scope, plan.needs_support())?;
    let (tracked, unread) = crate::script::check_dispatch_locations(
        &p.src,
        src,
        &initial,
        &after,
        Some((&ordinary, tests.as_deref())),
        None,
    )?;
    let concrete = after.iter().map(|text| plan.concrete(text, false)).collect::<Result<Vec<_>>>()?;
    ensure!(before == concrete, "changed concrete override instances in {id}: {before:?} -> {concrete:?}");
    let stage = src.parent().context("missing stage")?;
    if plan.needs_support() {
        let label = crate::support::publish(root, NAME, &support(false))?;
        let reference = support(true);
        fs::create_dir_all(stage.join("rust-reference"))?;
        fs::write(stage.join("rust-reference/rt_dispatch.rs"), &reference)?;
        crate::save_json(
            &stage.join(MANIFEST),
            &json!({"library":label,"reference_sha256":crate::reports::digest_bytes(reference.as_bytes())}),
        )?;
    }
    let adaptations = native.publish(stage, id)?;
    let public: BTreeMap<_, _> = plan.families.iter().filter(|(k, _)| !plan.test_only.contains(*k)).collect();
    crate::save_json(&stage.join("dispatch.json"), &json!(public))?;
    let limit = if absent.is_empty() {
        "Checked current library and test instantiations. Compare each client to check its concrete dispatch."
            .to_owned()
    } else {
        format!(
            "Library instantiations only. Tests need additional Cargo dev-dependencies {absent:?}. Compare each client separately."
        )
    };
    let report = json!({"classification":"experimental","rule":"resolved method forwarding",
        "limit":limit,"missing_test_dependencies":absent,"tracked_references":tracked,
        "files":files,"original_concrete":before,"concrete":concrete,"materialized_text_invocations":exposed,
        "native":adaptations,"deferred":plan.deferred,"unread_location_files":unread});
    Ok(Some(Applied { report, plan, checked: after }))
}

#[derive(Debug)]
pub(crate) struct ClientReports {
    pub dispatch: Option<Value>,
    pub selection: Option<Value>,
    pub scalars: Option<Value>,
    pub packed: Option<Value>,
    pub slice_output: Option<Value>,
    pub records: Option<Value>,
    pub byte_strings: Option<Value>,
}

pub(crate) fn client(
    root: &Path,
    libraries: &[(&str, &str)],
    externs: &[String],
    search: &str,
    src: &Path,
    r: &Resolver<'_>,
) -> Result<ClientReports> {
    use crate::resolve::Layer;
    let mut plan = Plan::default();
    let mut selectors = false;
    let mut records = false;
    let mut scalars = false;
    let mut arrays = false;
    for &(id, label) in libraries {
        let manifest = source(label, root);
        selectors |= manifest.with_file_name(crate::range_index::MANIFEST).try_exists()?;
        records |= manifest.with_file_name("records.json").try_exists()?;
        scalars |= manifest.with_file_name(crate::scalar_values::MANIFEST).try_exists()?;
        arrays |= manifest.with_file_name(crate::array_projection::MANIFEST).try_exists()?;
        r.client_evidence(id, &manifest)?;
        plan.import(id, &manifest)?;
    }
    let main = src.join("main.rs");
    if selectors {
        r.check_selector_client(externs, search, &main)?;
    }
    let dispatch = if !plan.families.is_empty() {
        let before = plan.concrete(&r.concrete_client(Layer::Original, externs, search, &main)?, true)?;
        let facts = r.forward_client(externs, search, &main)?;
        plan.uses(src, &facts)?;
        let changes = plan.change(src, "main.rs")?;
        crate::script::check_locations(src)?;
        let after = plan.concrete(&r.concrete_client(Layer::Forwarded, externs, search, &main)?, false)?;
        ensure!(before == after, "changed concrete override instances: {before:?} -> {after:?}");
        Some((after, changes))
    } else {
        None
    };
    let selection = crate::boolean::client(root, src, libraries.iter().map(|(_, label)| *label), externs, search, r)?;
    if selection.is_some()
        && let Some((after, _)) = &dispatch
    {
        let final_calls = plan.concrete(&r.concrete_client(Layer::Combined, externs, search, &main)?, false)?;
        ensure!(*after == final_calls, "boolean specialization changed concrete client dispatch");
    }
    let scalars =
        if scalars { Some(crate::scalar_values::client(root, libraries, externs, search, src, r)?) } else { None };
    if scalars.is_some() {
        let calls = r.concrete_client(Layer::Scalars, externs, search, &main)?;
        if let Some((after, _)) = &dispatch {
            ensure!(*after == plan.concrete(&calls, false)?, "integer translation changed concrete client dispatch");
        }
    }
    if arrays {
        let calls = r.concrete_client(Layer::Arrays, externs, search, &main)?;
        if let Some((after, _)) = &dispatch {
            ensure!(*after == plan.concrete(&calls, false)?, "array projection changed concrete client dispatch");
        }
    }
    let packed = crate::packed::client(root, src, libraries, externs, search, r)?;
    if packed.is_some()
        && let Some((after, _)) = &dispatch
    {
        let final_calls = plan.concrete(&r.concrete_client(Layer::Packed, externs, search, &main)?, false)?;
        ensure!(*after == final_calls, "record representation changed concrete client dispatch");
    }
    let slice_output = crate::slice_output::client(root, src, libraries, externs, search, r)?;
    if let Some((_, verified)) = &slice_output
        && let Some((after, _)) = &dispatch
    {
        let observations =
            verified.observations(&[r.concrete_client(Layer::SliceOutput, externs, search, &main)?])?;
        let final_calls = plan.concrete(&observations[0], false)?;
        ensure!(*after == final_calls, "slice indexing changed concrete client dispatch");
    }
    let records = if records {
        let evidence = crate::projection::cycle::driver(src, externs, search, r)?;
        if let Some((after, _)) = &dispatch {
            let concrete = r.concrete_client(Layer::Records, externs, search, &main)?;
            let calls = if let Some((_, verified)) = &slice_output {
                let observations = verified.observations(&[concrete])?;
                plan.concrete(&observations[0], false)?
            } else {
                plan.concrete(&concrete, false)?
            };
            ensure!(*after == calls, "associated record rewrite changed concrete client dispatch");
        }
        Some(evidence)
    } else {
        None
    };
    let byte_strings = crate::slice_owner::exported::overlay::driver(root, libraries, externs, search, src, r)?;
    if byte_strings.is_some() {
        let concrete = r.concrete_client(Layer::ByteStrings, externs, search, &main)?;
        if let Some((after, _)) = &dispatch {
            let calls = if let Some((_, verified)) = &slice_output {
                plan.concrete(&verified.observations(&[concrete])?[0], false)?
            } else {
                plan.concrete(&concrete, false)?
            };
            ensure!(*after == calls, "byte string translation changed concrete client dispatch");
        }
    }
    let dispatch = if let Some((after, changes)) = dispatch {
        Some(json!({"concrete":after,"files":changes,"deferred":plan.deferred,"sha256":crate::reports::digest(&main)?}))
    } else {
        None
    };
    Ok(ClientReports {
        dispatch,
        selection,
        scalars,
        packed,
        records,
        byte_strings,
        slice_output: slice_output.map(|(report, _)| report),
    })
}
