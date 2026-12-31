//! Materialize &str and &[T] when Rattle can't instantiate a local
//! trait's blanket reference implementation with an unsized pointee.
//! Rust already has these implementations via the blanket. Check the
//! added methods in a separate coherence control, and leave that blanket
//! intact for generic callers in the emitted code.
use crate::{graph::Package, resolve::Resolver, storage::at};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    ops::Range,
    path::{Path, PathBuf},
};

mod source;
#[cfg(test)]
mod tests;

pub const MANIFEST: &str = "ref_delegates.json";

#[derive(PartialEq, Eq)]
struct Site {
    path: String,
    name: String,
    file: PathBuf,
    at: usize,
    template: Range<usize>,
    text: bool,
    slice: bool,
    methods: Vec<String>,
}
type Sites = BTreeMap<String, Site>;
type Expected = BTreeMap<(String, String), (usize, usize)>;

fn inventory(src: &Path, rows: &str) -> Result<Sites> {
    let mut sites = Sites::new();
    for row in rows.lines().filter(|r| r.starts_with("ref_delegate\t")) {
        let parts = row.split('\t').collect::<Vec<_>>();
        let [_, path, name, start, text, slice, methods, begin, end] = parts.as_slice() else {
            bail!("invalid reference delegate")
        };
        let (file, pos) = at(src, start)?;
        let (a, lo) = at(src, begin)?;
        let (b, hi) = at(src, end)?;
        let methods = if methods.is_empty() { vec![] } else { methods.split(',').map(str::to_owned).collect() };
        let site = Site {
            path: (*path).into(),
            name: (*name).into(),
            file,
            at: pos,
            template: lo..hi,
            text: text.parse()?,
            slice: slice.parse()?,
            methods,
        };
        ensure!(
            site.file == a
                && site.file == b
                && lo < hi
                && (site.text || site.slice)
                && !name.is_empty()
                && path.starts_with("::")
                && sites.insert(site.path.clone(), site).is_none(),
            "ambiguous reference delegate or template outside its module"
        );
    }
    Ok(sites)
}

struct File {
    original: String,
    control: String,
    output: String,
}
pub(crate) struct Prepared {
    files: BTreeMap<PathBuf, File>,
    report: Value,
}

impl Prepared {
    pub fn finish(self) -> Result<Value> {
        for (file, f) in &self.files {
            ensure!(
                fs::read_to_string(file)? == f.original,
                "another translation changed the reference delegate file {}",
                file.display()
            );
        }
        for (file, f) in self.files {
            fs::write(file, f.output)?;
        }
        Ok(self.report)
    }
}

// Remove only the new method definitions, by compiler definition hash,
// and compare the complete remaining MIR with the original.
fn verify(src: &Path, sites: &Sites, expected: &Expected, before: &str, response: &str) -> Result<usize> {
    let (rows, mir) = response.split_once("ref-delegates-complete\n").context("missing reference checking results")?;
    let mut matches = BTreeSet::new();
    let mut remove = BTreeSet::new();
    for row in rows.lines() {
        let parts = row.split('\t').collect::<Vec<_>>();
        let ["ref_match", path, kind, from, to, hash, names] = parts.as_slice() else {
            bail!("invalid reference check response")
        };
        let Some(site) = sites.get(*path) else { continue };
        let key = ((*path).to_owned(), (*kind).to_owned());
        let (old, new) = *expected.get(&key).context("unexpected concrete reference implementation")?;
        let (a, x) = at(src, from)?;
        let (b, y) = at(src, to)?;
        ensure!(
            a == site.file
                && b == a
                && x == old
                && y == new
                && matches.insert(key)
                && *names == site.methods.join(",")
                && hash.starts_with("DefPathHash(")
                && hash.ends_with(')'),
            "invalid reference delegate identity"
        );
        for name in &site.methods {
            ensure!(remove.insert(format!(" {hash}>::{name}(")), "duplicate concrete method");
        }
    }
    ensure!(matches.len() == expected.len(), "missing or different concrete reference implementation");
    let mut remaining = String::with_capacity(mir.len());
    let mut lines = mir.split_inclusive('\n');
    while let Some(line) = lines.next() {
        if line.starts_with("fn ")
            && line.contains("<impl at ")
            && let Some(key) = remove.iter().find(|key| line.contains(*key)).cloned()
        {
            remove.remove(&key);
            ensure!(lines.any(|l| l == "}\n"), "unfinished concrete method");
            // rustc inserts a blank line between bodies, never after
            // the last body. Remove the matching separator as well.
            match lines.next() {
                Some("\n") => {}
                None if remaining.ends_with("}\n\n") => {
                    remaining.pop();
                }
                _ => bail!("invalid concrete method boundary"),
            }
        } else {
            remaining.push_str(line);
        }
    }
    ensure!(remove.is_empty(), "missing concrete reference methods");
    crate::mir_labels::compare(before, &remaining).context("reference control changed an existing operation")
}

pub fn prepare(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, rows: &str) -> Result<Option<Prepared>> {
    if !rows.lines().any(|s| s.starts_with("ref_delegate\t")) {
        return Ok(None);
    }
    let sites = inventory(src, rows)?;
    ensure!(
        sites == inventory(src, &r.discover_mode(id, p, src, !p.test)?)?,
        "different reference implementations in tests"
    );
    let mut grouped = BTreeMap::<_, Vec<_>>::new();
    for s in sites.values() {
        grouped.entry(s.file.clone()).or_default().push(s);
    }
    let mut files = BTreeMap::new();
    let mut expected = Expected::new();
    for (file, group) in grouped {
        let f = source::edit(&group, fs::read_to_string(&file)?, &mut expected)?;
        files.insert(file, f);
    }
    let before = [r.staged_mir(id, p, src, false)?, r.staged_mir(id, p, src, true)?];
    let tracked = [r.forward(id, p, src, false)?, r.forward(id, p, src, true)?];
    let check = (|| -> Result<_> {
        for (file, f) in &files {
            fs::write(file, &f.control)?;
        }
        let mut labels = vec![];
        let mut locations = vec![];
        for (test, mir) in [false, true].into_iter().zip(before) {
            r.check_lints(id, p, src, test)?;
            labels.push(verify(src, &sites, &expected, &mir, &r.ref_delegates(id, p, src, test)?)?);
            locations.push(r.forward(id, p, src, test)?);
        }
        let observed = crate::script::check_forward_locations(&p.src, src, &tracked[0], Some(&tracked[1]), &locations)?;
        Ok((labels, observed))
    })();
    for (file, f) in &files {
        fs::write(file, &f.original)?;
    }
    let (labels, observed) = check?;
    let mut entries = vec![];
    for ((path, kind), (_, pos)) in expected {
        let s = &sites[&path];
        entries.push(json!({"trait":path,"pointee":kind,"methods":s.methods,"file":s.file.strip_prefix(src)?,
            "original":s.at,"generated":pos}));
    }
    let report = json!({"classification":"experimental","rule":"shared reference delegates","implementations":entries,"renumbered_allocations":labels,
        "tracked_references":observed,
        "verification":"Rust checked the method targets, arguments, concrete MIR and all existing bodies in the library and tests.",
        "limit":"Only the Rust coherence control narrows the blanket to Sized. The emitted Rattle dialect keeps the blanket and adds explicit impls which overlap it under Rust rules."});
    Ok(Some(Prepared { files, report }))
}
