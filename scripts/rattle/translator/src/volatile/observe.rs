//! Match a family of calls by compiler definition. Never propagate a bound by
//! the spelling of a method or by the independent presence of two fields.
use super::*;
use crate::storage::at;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Location {
    pub file: PathBuf,
    pub byte: usize,
}

fn location(src: &Path, site: &str) -> Result<Location> {
    let (path, byte) = at(src, site)?;
    Ok(Location { file: path.strip_prefix(src)?.into(), byte })
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Method {
    pub location: Location,
    pub parameter: String,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Access {
    pub owner: String,
    pub operation: String,
    pub location: Location,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Family {
    pub methods: BTreeMap<String, Method>,
    pub accesses: BTreeSet<Access>,
}

impl Family {
    pub fn identity(&self) -> Identity {
        Identity {
            methods: self.methods.iter().map(|(key, m)| (key.clone(), m.parameter.clone())).collect(),
            operations: self.accesses.iter().map(|s| (s.owner.clone(), s.operation.clone())).collect(),
        }
    }
    pub fn inspect(src: &Path, rows: &str) -> Result<Self> {
        let mut accesses = BTreeSet::new();
        let mut methods = BTreeMap::new();
        let mut edges = BTreeMap::<&str, Vec<(&str, bool)>>::new();
        let mut required = BTreeSet::new();
        for row in rows.lines() {
            match row.split('\t').collect::<Vec<_>>().as_slice() {
                ["access", owner, op @ ("read" | "write"), site, param] if *param != "-" => {
                    ensure!(
                        accesses.insert(Access {
                            owner: (*owner).into(),
                            operation: (*op).into(),
                            location: location(src, site)?
                        }),
                        "duplicate volatile operation"
                    );
                    required.insert((*owner, *param));
                }
                ["method", key, site, param] => {
                    ensure!(methods.insert(*key, (*site, *param)).is_none(), "ambiguous method key");
                }
                ["edge", callee, caller, forwarded] => {
                    edges.entry(callee).or_default().push((*caller, forwarded.parse()?));
                }
                _ => bail!("unsupported volatile observation: {row}"),
            }
        }
        ensure!(
            accesses.iter().map(|s| s.operation.as_str()).collect::<BTreeSet<_>>() == BTreeSet::from(["read", "write"]),
            "require both volatile operations"
        );
        let mut pending = required.into_iter().collect::<Vec<_>>();
        let mut selected = BTreeMap::new();
        while let Some((name, param)) = pending.pop() {
            let &(site, declared) = methods.get(name).context("missing volatile method declaration")?;
            ensure!(declared == param, "volatile payload differs from the impl parameter");
            if selected.contains_key(name) {
                continue;
            }
            selected.insert(name.to_owned(), Method { location: location(src, site)?, parameter: param.into() });
            for &(caller, forwarded) in edges.get(name).into_iter().flatten() {
                ensure!(forwarded, "volatile payload changed in {caller}");
                let &(_, p) = methods.get(caller).context("volatile caller must be an inherent method")?;
                pending.push((caller, p));
            }
        }
        Ok(Self { methods: selected, accesses })
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Payload {
    pub name: String,
    pub location: Location,
    pub fields: [String; 2],
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Caller {
    pub payload: Payload,
    pub calls: BTreeMap<String, usize>,
}

impl Caller {
    pub fn inspect(src: &Path, rows: &str, methods: &BTreeMap<String, String>) -> Result<Self> {
        let mut payloads = BTreeSet::new();
        let mut calls = BTreeMap::new();
        for row in rows.lines() {
            let fields = row.split('\t').collect::<Vec<_>>();
            let ["client", target, _, site, rest @ ..] = fields.as_slice() else {
                bail!("invalid volatile caller row: {row}")
            };
            if !methods.contains_key(*target) {
                continue;
            }
            location(src, site)?;
            let [name, pos, a, b] = rest else { bail!("unadmitted concrete payload at {site}") };
            let mut offsets = BTreeSet::new();
            for field in [a, b] {
                let pieces = field.split(':').collect::<Vec<_>>();
                let [_, at @ ("0" | "8"), "data" | "function"] = pieces.as_slice() else {
                    bail!("invalid pointer field")
                };
                ensure!(offsets.insert(*at), "overlapping pointer fields");
            }
            payloads.insert(Payload {
                name: (*name).into(),
                location: location(src, pos)?,
                fields: [(*a).into(), (*b).into()],
            });
            *calls.entry((*target).into()).or_default() += 1;
        }
        ensure!(payloads.len() == 1, "require exactly one observed two-pointer payload per consumer");
        Ok(Self { payload: payloads.pop_first().unwrap(), calls })
    }
}
