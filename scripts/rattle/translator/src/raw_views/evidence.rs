//! Select the wrapper pair by compiler identities. A new use of the
//! dynamic form must fit this inventory in both active configurations.
use anyhow::{Context, Result, bail, ensure};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
};

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Wrapper {
    pub path: String,
    pub declaration: usize,
    pub pointer: usize,
    pub marker: usize,
    pub copy: usize,
    pub clone: usize,
    pub read: usize,
}

#[derive(Debug, Eq, PartialEq)]
pub(super) struct Evidence {
    pub file: PathBuf,
    pub shared: Wrapper,
    pub unique: Wrapper,
    pub convert: usize,
    pub raw: usize,
    pub creations: BTreeSet<String>,
    pub uses: BTreeSet<(String, String, String)>,
    pub from: BTreeMap<usize, usize>,
    pub expose: BTreeMap<usize, usize>,
    pub exports: BTreeSet<usize>,
}

fn site<'a>(src: &Path, value: &'a str) -> Result<(&'a Path, usize)> {
    let (file, at) = value.rsplit_once(':').context("expanded or missing pointer view site")?;
    let file = Path::new(file);
    let path = file.strip_prefix(src).context("pointer view outside staged crate")?;
    ensure!(file.canonicalize()?.starts_with(src.canonicalize()?), "pointer view outside staged tree");
    Ok((path, at.parse()?))
}

fn once(out: &mut Option<usize>, at: usize) -> Result<()> {
    ensure!(out.replace(at).is_none_or(|old| old == at), "multiple implementations of one pointer view operation");
    Ok(())
}

pub(super) fn inventory(src: &Path, records: &str) -> Result<Evidence> {
    let rows: Vec<_> = records
        .lines()
        .filter(|s| s.starts_with("raw_") || s.starts_with("export\t"))
        .map(|s| s.split('\t').collect::<Vec<_>>())
        .collect();
    let mut pair = BTreeMap::new();
    for row in &rows {
        let ["raw_decl", owner, kind, exported, path, pointer, marker] = row.as_slice() else { continue };
        if !rows.iter().any(|r| r.starts_with(&["raw_use", owner])) {
            continue;
        }
        ensure!(*exported == "false", "reachable pointer wrapper {path}");
        ensure!(
            pair.insert(*kind, (*owner, *path, *pointer, *marker)).is_none(),
            "multiple {kind} dynamic pointer wrappers"
        );
    }
    let &(shared, _, _, _) = pair.get("shared").context("no private shared NonNull view of dyn")?;
    let &(unique, _, _, _) = pair.get("unique").context("no matching private mutable NonNull view of dyn")?;
    let file = site(src, shared)?.0;
    let local = |loc: &str| -> Result<usize> {
        let (other, at) = site(src, loc)?;
        ensure!(file == other, "pointer view definitions must be in one module");
        Ok(at)
    };
    let mut methods = BTreeMap::new();
    let mut from = BTreeMap::new();
    let mut expose = BTreeMap::new();
    let mut exports = BTreeSet::new();
    let mut creations = BTreeSet::new();
    let mut uses = BTreeSet::new();
    let (mut convert, mut raw, mut read, mut write) = (None, None, None, None);
    for row in &rows {
        match row.as_slice() {
            ["raw_impl", id, kind, at] if *id == shared || *id == unique => {
                ensure!(matches!(*kind, "copy" | "clone"), "unsupported trait on pointer wrapper");
                ensure!(methods.insert((*id, *kind), local(at)?).is_none(), "ambiguous pointer impl");
            }
            ["raw_cast", id, ..] if *id == shared || *id == unique => {
                bail!("direct wrapper unsizing has no checked raw construction")
            }
            ["raw_new", id, at, ctor] if *id == shared || *id == unique => {
                ensure!(*id == shared && *ctor != "unsupported", "unrecognized construction of a dynamic pointer view");
                once(&mut raw, local(ctor)?)?;
                site(src, at)?;
                ensure!(creations.insert(at.to_string()), "duplicate pointer view creation");
            }
            ["raw_use", id, at, method, target] if *id == shared || *id == unique => {
                site(src, at)?;
                match (*id == shared, *method, *target) {
                    (true, "return" | "tail" | "local", "-") => (),
                    (true, _, "ref") => once(&mut read, local(method)?)?,
                    (true, _, to) if to == unique => once(&mut convert, local(method)?)?,
                    (false, _, "mut") => once(&mut write, local(method)?)?,
                    _ => bail!("unsupported dynamic pointer view use at {at}"),
                }
                ensure!(
                    uses.insert((id.to_string(), at.to_string(), method.to_string())),
                    "duplicate dynamic pointer use"
                );
            }
            ["export", at] => {
                if let Ok(offset) = local(at) {
                    exports.insert(offset);
                }
            }
            [op @ ("raw_from" | "raw_expose"), method, at] => {
                if let Ok(offset) = local(method) {
                    let map = if *op == "raw_from" { &mut from } else { &mut expose };
                    ensure!(map.insert(offset, local(at)?).is_none(), "ambiguous {op} in pointer module");
                }
            }
            _ => {}
        }
    }
    let wrapper = |kind, read: Option<usize>| -> Result<_> {
        let (id, path, pointer, marker) = pair[kind];
        Ok(Wrapper {
            path: path.to_owned(),
            declaration: local(id)?,
            pointer: local(pointer)?,
            marker: local(marker)?,
            copy: *methods.get(&(id, "copy")).context("expected unconditional Copy")?,
            clone: *methods.get(&(id, "clone")).context("expected unconditional Clone")?,
            read: read.context("missing direct pointer view read")?,
        })
    };
    Ok(Evidence {
        file: file.to_owned(),
        shared: wrapper("shared", read)?,
        unique: wrapper("unique", write)?,
        convert: convert.context("missing view conversion")?,
        raw: raw.context("missing raw unsizing site")?,
        creations,
        uses,
        from,
        expose,
        exports,
    })
}
