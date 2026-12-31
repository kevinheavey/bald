//! Join rustc locations to the staged files before making any edits.
//! The records are from the current Cargo unit, with all cfgs applied.
use anyhow::{Context, Result, bail, ensure};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
};

#[derive(Debug, Default, PartialEq, Eq)]
pub(super) struct Sites {
    pub declaration: usize,
    pub slots: BTreeSet<usize>,
    pub literals: BTreeSet<usize>,
    pub reads: BTreeSet<usize>,
    pub references: BTreeSet<(usize, String)>,
}

#[derive(Debug, Default)]
pub(super) struct File {
    pub tables: Vec<Sites>,
    pub lifetimes: BTreeMap<usize, usize>,
    targets: BTreeMap<usize, Vec<String>>,
    pub calls: BTreeMap<usize, Vec<usize>>,
}

impl File {
    pub fn target(&self, at: usize) -> Result<&str> {
        let items = self.targets.get(&at).context("expected a direct Rust function item for callback")?;
        let [one] = items.as_slice() else { bail!("repeated callback expression at {at}") };
        ensure!(!one.ends_with("\t?"), "unsupported generic callback substitution at {at}");
        Ok(one)
    }
}

pub(super) type Inventory = BTreeMap<PathBuf, File>;

fn site<'a>(src: &Path, value: &'a str) -> Result<(&'a Path, usize)> {
    let (file, at) = value.rsplit_once(':').context("macro-generated callback table use")?;
    let file = Path::new(file);
    let relative = file.strip_prefix(src).context("callback table outside staged source")?;
    ensure!(file.canonicalize()?.starts_with(src.canonicalize()?), "callback source outside staging");
    Ok((relative, at.parse()?))
}

pub(super) fn inventory(src: &Path, records: &str) -> Result<Inventory> {
    let mut files = Inventory::new();
    let rows =
        records.lines().filter(|s| s.starts_with("cb_")).map(|s| s.split('\t').collect::<Vec<_>>()).collect::<Vec<_>>();
    // Only select private tables that are actually constructed. Types
    // visible through an external API must retain their original layout.
    for row in &rows {
        let ["cb_table", owner, public] = row.as_slice() else { continue };
        if !rows.iter().any(|r| r.starts_with(&["cb_new", owner])) {
            continue;
        }
        ensure!(*public == "false", "public callback table at {owner}");
        let (path, declaration) = site(src, owner)?;
        let mut table = Sites { declaration, ..Sites::default() };
        for row in &rows {
            let [kind, name, field, rest @ ..] = row.as_slice() else { continue };
            if name != owner {
                continue;
            }
            let dest = match *kind {
                "cb_slot" => &mut table.slots,
                "cb_new" => &mut table.literals,
                "cb_read" => {
                    ensure!(rest == ["true"], "callback field read through a non-reference at {field}");
                    &mut table.reads
                }
                "cb_ref" => {
                    let [context] = rest else { bail!("bad callback reference record") };
                    ensure!(
                        matches!(*context, "local" | "receiver" | "parameter" | "storage" | "tail" | "return"),
                        "callback reference escapes checked dispatch at {field}"
                    );
                    let (other, at) = site(src, field)?;
                    ensure!(
                        other == path && table.references.insert((at, context.to_string())),
                        "ambiguous or cross-file callback reference at {field}"
                    );
                    continue;
                }
                _ => continue,
            };
            let (other, at) = site(src, field)?;
            ensure!(other == path && dest.insert(at), "repeated or cross-file callback site {field}");
        }
        ensure!(!table.slots.is_empty() && !table.reads.is_empty(), "callback table missing fields or uses at {owner}");
        ensure!(
            table.references.iter().filter(|(_, ctx)| ctx == "receiver").count() == table.reads.len(),
            "unaccounted callback receivers at {owner}"
        );
        files.entry(path.to_owned()).or_default().tables.push(table);
    }
    for row in rows {
        match row.as_slice() {
            ["cb_target", loc, function, args] => {
                if !loc.starts_with(src.to_str().context("invalid source path")?) {
                    continue;
                }
                let (file, at) = site(src, loc)?;
                files
                    .entry(file.into())
                    .or_default()
                    .targets
                    .entry(at)
                    .or_default()
                    .push(format!("{function}\t{args}"));
            }
            ["cb_lifetimes", loc, count] if *loc != "expanded" => {
                let (file, at) = site(src, loc)?;
                let info = files.entry(file.into()).or_default();
                ensure!(info.lifetimes.insert(at, count.parse()?).is_none(), "ambiguous callback field type at {loc}");
            }
            ["cb_call", loc, def] if *loc != "expanded" && *def != "expanded" => {
                let (file, at) = site(src, loc)?;
                let (origin, method) = site(src, def)?;
                if file == origin {
                    files.entry(file.into()).or_default().calls.entry(at).or_default().push(method);
                }
            }
            _ => (),
        }
    }
    for file in files.values_mut() {
        file.tables.sort_by_key(|t| t.declaration);
    }
    Ok(files)
}
