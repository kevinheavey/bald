//! A positive usize checked inside an inline constant can move to an
//! associated constant of a concrete marker in a closed application.
//! Discover values and forwarding edges by Rust definition and parameter.
//! This pass never runs for a standalone library.
use super::*;
use crate::{graph::Package, resolve::Resolver};
pub(super) mod client;
#[cfg(test)]
mod locked;
mod predecessor;
mod source;
#[cfg(test)]
mod tests;
mod verify;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Site {
    key: String,
    param: String,
    file: PathBuf,
    at: usize,
}
impl Site {
    fn read(key: &str, param: &str, site: &str) -> Result<Self> {
        let (file, at) = location(site).context("invalid const parameter site")?;
        ensure!(key.contains("::") && key.contains('@') && !param.is_empty(), "invalid const parameter");
        Ok(Self { key: key.into(), param: param.into(), file: file.into(), at })
    }
    fn unit(&self) -> &str {
        self.key.split_once("::").unwrap().0
    }
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Guard {
    function: Site,
    expression: usize,
}

#[derive(Default, Clone)]
struct Index {
    guards: BTreeSet<Guard>,
    previous: BTreeMap<Guard, BTreeSet<Site>>,
    instances: BTreeMap<String, BTreeSet<usize>>,
    concrete: BTreeMap<String, BTreeSet<usize>>,
    callers: BTreeMap<String, BTreeSet<Site>>,
    unknown: BTreeSet<String>,
}
impl Index {
    fn extend(&mut self, text: &str) -> Result<()> {
        for row in text.lines() {
            match *row.split('\t').collect::<Vec<_>>().as_slice() {
                ["I", key, n] => {
                    self.instances.entry(key.into()).or_default().insert(n.parse()?);
                }
                ["P", key, param, at, expr, bound, item] => {
                    let function = Site::read(key, param, at)?;
                    let (path, expression) = location(expr).context("invalid predecessor position")?;
                    ensure!(function.file == Path::new(path), "predecessor outside its owner");
                    self.previous
                        .entry(Guard { function, expression })
                        .or_default()
                        .insert(Site::read(key, bound, item)?);
                }
                ["C", key, n] => {
                    self.concrete.entry(key.into()).or_default().insert(n.parse()?);
                }
                ["F", key, owner, param, at] => {
                    self.callers.entry(key.into()).or_default().insert(Site::read(owner, param, at)?);
                }
                ["U", key] => {
                    self.unknown.insert(key.into());
                }
                ["G", owner, param, at, expression] => {
                    let function = Site::read(owner, param, at)?;
                    let (path, byte) = location(expression).context("invalid constant position")?;
                    ensure!(function.file == Path::new(path), "const block outside its owner");
                    self.guards.insert(Guard { function, expression: byte });
                }
                _ => bail!("invalid width observation"),
            }
        }
        Ok(())
    }
    fn family(&self, guard: &Guard) -> Result<Family> {
        let mut sites = BTreeMap::new();
        let mut widths = BTreeSet::new();
        let mut pending = vec![&guard.function];
        while let Some(site) = pending.pop() {
            let key = &site.key;
            if let Some(old) = sites.insert(key.clone(), site.clone()) {
                ensure!(old == *site, "different positions for {key}");
                continue;
            }
            ensure!(!self.unknown.contains(key), "unresolved constant argument for {key}");
            pending.extend(self.callers.get(key).into_iter().flatten());
            widths.extend(self.concrete.get(key).into_iter().flatten().copied());
        }
        ensure!(!widths.contains(&0), "zero would fail the original inline constant");
        Ok(Family { sites, widths })
    }
}
struct Family {
    sites: BTreeMap<String, Site>,
    widths: BTreeSet<usize>,
}
pub(super) struct Applied {
    pub patch: anchors::Change,
    // Only the original checked block, its associated constant read, and
    // the appended marker implementations have new reference records.
    original: Option<Range<usize>>,
    read: Option<Range<usize>>,
    added: Option<Range<usize>>,
    marker: String,
    checked: Option<Witness>,
}
struct Witness {
    param: String,
    values: BTreeSet<usize>,
    kind: Kind,
}
enum Kind {
    NonZero,
    Predecessor,
}

fn local(r: &Resolver<'_>, p: &Package, unit: &str, test: bool) -> Result<Index> {
    let mut index = Index::default();
    index.extend(&r.widths(unit, p, test)?)?;
    Ok(index)
}

fn propose(
    graph: &Graph,
    order: &[String],
    index: &Index,
    guard: &Guard,
    dir: &Path,
) -> Result<BTreeMap<String, (Package, Applied)>> {
    let available = order.iter().map(|n| (ident(n), n)).collect::<BTreeMap<_, _>>();
    let regular = index.family(guard)?;
    let units = regular.sites.values().map(Site::unit).collect::<BTreeSet<_>>();
    let provider = guard.function.unit();
    let mut all = index.clone();
    let mut before = BTreeMap::new();
    {
        let r = Resolver::new(graph)?;
        for &unit in &units {
            let name = *available.get(unit).context("forwarded size leaves selected libraries")?;
            let p = &graph[name];
            ensure!(
                !p.external && !p.test && p.cargo_source.is_none() && p.binaries.is_empty(),
                "width projection requires unmodified workspace libraries"
            );
            ensure!(
                unit == provider || p.deps.iter().any(|n| ident(n) == provider),
                "no direct import of width marker"
            );
            let mut locations = vec![];
            for test in [false, true] {
                let observed = local(&r, p, unit, test)?;
                if unit == provider {
                    ensure!(observed.guards.contains(guard), "checked constant changes in test={test}");
                }
                // A local resolver can use different crate identities than Cargo.
                // Require exactly the same sites and forwarding edges in both modes.
                for site in regular.sites.values() {
                    let selected = index
                        .callers
                        .get(&site.key)
                        .into_iter()
                        .flatten()
                        .filter(|s| s.unit() == unit)
                        .collect::<BTreeSet<_>>();
                    let actual = observed
                        .callers
                        .get(&site.key)
                        .into_iter()
                        .flatten()
                        .filter(|s| s.unit() == unit)
                        .collect::<BTreeSet<_>>();
                    ensure!(actual == selected, "different forwarding sites in test={test} for {unit}");
                    if let Some(ns) = observed.concrete.get(&site.key) {
                        if !test {
                            ensure!(ns.is_subset(&regular.widths), "uncaptured library argument");
                        }
                        all.concrete.entry(site.key.clone()).or_default().extend(ns);
                    }
                    ensure!(!observed.unknown.contains(&site.key), "unresolved local width");
                }
                r.check_lints(unit, p, &p.src, test)?;
                locations.push(r.forward(unit, p, &p.src, test)?);
            }
            before.insert(name, locations);
        }
    }
    let family = all.family(guard)?;
    ensure!(!family.widths.is_empty(), "no concrete calls to the checked constant");
    let mut projected = graph.clone();
    let mut changes = BTreeMap::new();
    for &unit in &units {
        let name = available[unit];
        let p = &graph[name];
        let copy = crate::resources::snapshot(p, &dir.join(unit))?;
        let applied = source::write(&family, &regular.widths, guard, unit, p, &copy)?;
        projected.insert(name.clone(), copy);
        changes.insert(name.clone(), applied);
    }
    {
        let r = Resolver::new(&projected)?;
        for (name, change) in &mut changes {
            let unit = ident(name);
            let p = &projected[name];
            let mut after = vec![];
            for test in [false, true] {
                r.check_lints(&unit, p, &p.src, test)?;
                after.push(r.forward(&unit, p, &p.src, test)?);
            }
            let old = &before[name];
            let n = crate::script::check_projected_locations(&graph[name].src, &p.src, old, &after)?;
            change.patch.report["tracked_references"] = json!(n);
            crate::resources::verify(p)?;
        }
    }
    Ok(changes
        .into_iter()
        .map(|(name, change)| {
            let p = projected.remove(&name).unwrap();
            (name, (p, change))
        })
        .collect())
}

pub(super) fn prepare(
    original: &Path,
    graph: &mut Graph,
    order: &[String],
    copies: &Path,
    report: &mut Value,
) -> Result<BTreeMap<String, Applied>> {
    let mut index = Index::default();
    for file in records(original)? {
        let path = original.join(file.with_extension("widths"));
        index
            .extend(&fs::read_to_string(&path).with_context(|| format!("missing width capture {}", path.display()))?)?;
    }
    let mut applied = BTreeMap::new();
    let mut refusals = vec![];
    for (i, guard) in index.guards.iter().enumerate() {
        let dir = copies.join(format!("widths-{i}"));
        match propose(graph,order,&index,guard,&dir) {
            Ok(patches)=>{
                for (name,(package,change)) in patches{
                    ensure!(!applied.contains_key(&name),"overlapping width edits");
                    graph.insert(name.clone(),package);
                    applied.insert(name,change);
                }
            }
            Err(e)=>refusals.push(json!({"parameter":guard.function.key,"reason":format!("{e:#}").chars().take(1200).collect::<String>()})),
        }
    }
    for (i, (guard, bounds)) in index.previous.iter().enumerate() {
        let dir = copies.join(format!("previous-{i}"));
        match predecessor::propose(graph, order, &index, guard, bounds, &dir) {
            Ok((name, package, change)) => {
                ensure!(!applied.contains_key(&name), "overlapping width edits");
                graph.insert(name.clone(), package);
                applied.insert(name, change);
            }
            Err(e) => refusals.push(json!({"parameter": guard.function.key,
                "reason": format!("{e:#}").chars().take(1200).collect::<String>()})),
        }
    }
    report["width_refusals"] = json!(refusals);
    Ok(applied)
}

pub(super) fn validate(before: &Path, after: &Path, unit: &str, change: &Applied) -> Result<()> {
    verify::validate(before, after, unit, change)
}
