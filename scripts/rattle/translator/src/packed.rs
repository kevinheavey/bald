//! Translate packed C records, exported C unions and the Rust expressions
//! accessing them as a unit. No unaligned integer reference is created.
//! The original field type is part of the consumer contract, so even a
//! re-export-only crate has to carry the registry and revised metadata.
mod edit;
mod nominal;
#[cfg(test)]
mod tests;

use crate::{
    graph::{Package, ident},
    resolve::{Layer, Resolver},
    storage::at,
    test_scope::TestScope,
};
use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum FieldKind {
    Plain,
    Integer(String),
    Nominal(nominal::Id),
    Payload(String),
    Member,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
struct Field {
    kind: FieldKind,
    rust_type: String,
    offset: usize,
    bytes: usize,
    align: usize,
}

impl Field {
    fn wrapped(&self) -> bool {
        self.kind != FieldKind::Plain
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Representation {
    Packed(usize),
    Union,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
struct Record {
    size: usize,
    align: usize,
    representation: Representation,
    fields: BTreeMap<String, Field>,
}
type Registry = BTreeMap<String, Record>;
type Position = (PathBuf, usize);

fn manifest(root: &Path, label: &str) -> PathBuf {
    root.join(label.trim_start_matches("//")).join("packed.json")
}

pub fn candidate<'a>(root: &Path, labels: impl Iterator<Item = &'a str>, facts: &str) -> Result<bool> {
    if facts.lines().any(|l| l == "packed_candidate") {
        return Ok(true);
    }
    for label in labels {
        if manifest(root, label).try_exists()? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn imported<'a>(root: &Path, labels: impl Iterator<Item = &'a str>) -> Result<Registry> {
    let mut records = Registry::new();
    for label in labels {
        let file = manifest(root, label);
        if !file.try_exists()? {
            continue;
        }
        let dep: Registry = serde_json::from_slice(&fs::read(file)?)?;
        ensure!(!dep.is_empty(), "empty packed dependency");
        for (path, record) in dep {
            ensure!(
                records.insert(path, record.clone()).is_none_or(|old| old == record),
                "conflicting packed representations"
            );
        }
    }
    Ok(records)
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
struct Access {
    file: PathBuf,
    start: usize,
    end: usize,
    owner: String,
    field: String,
    op: String,
}

// An initializer may itself be the entire argument of a packed-field
// store. Those two edits legitimately operate on the same source range.
fn site_kind(op: &str) -> &'static str {
    match op {
        "read" | "part" | "projection" | "address" => "read",
        "make" => "make",
        _ => "store",
    }
}

#[derive(Default)]
struct Plan {
    records: Registry,
    declarations: BTreeMap<Position, String>,
    rust_layout: BTreeSet<String>,
    ids: BTreeMap<String, Position>,
    accesses: BTreeSet<Access>,
    unchanged: BTreeSet<(String, String, &'static str)>,
}

impl Plan {
    fn resolve(src: &Path, imported: &Registry, facts: &str) -> Result<Self> {
        ensure!(facts.lines().last() == Some("packed-complete"), "incomplete packed inventory");
        let mut plan = Self { records: imported.clone(), ..Default::default() };
        let mut rows = Vec::new();
        let mut foreign = BTreeSet::new();
        for row in facts.lines() {
            match row.split('\t').collect::<Vec<_>>().as_slice() {
                ["packed-complete"] => (),
                ["foreign", key] => {
                    foreign.insert(*key);
                }
                ["unsupported", key] => bail!("unsupported packed layout {key}"),
                ["rust-layout", key] => ensure!(plan.rust_layout.insert((*key).into()), "duplicate Rust layout"),
                ["nominal", key, place] => {
                    let pos = at(src, place).context("expanded nominal integer")?;
                    ensure!(
                        plan.ids.insert((*key).into(), pos.clone()).is_none_or(|prior| prior == pos),
                        "ambiguous nominal integer"
                    );
                }
                ["record", key, place, size, align, _] | ["union", key, place, size, align] => {
                    let representation = if let Some(pack) = row.split('\t').nth(5) {
                        Representation::Packed(pack.parse()?)
                    } else {
                        Representation::Union
                    };
                    let record =
                        Record { size: size.parse()?, align: align.parse()?, representation, fields: BTreeMap::new() };
                    let decl = at(src, place).context("expanded packed declaration")?;
                    ensure!(plan.declarations.insert(decl, (*key).into()).is_none(), "ambiguous packed declaration");
                    ensure!(plan.records.insert((*key).into(), record).is_none(), "duplicate packed identity {key}");
                }
                ["field", key, name, kind, offset, bytes, align, rust_type] => {
                    ensure!(!imported.contains_key(*key), "unexpected nonlocal packed definition");
                    let record = plan.records.get_mut(*key).context("field without a record")?;
                    let kind = match *kind {
                        "plain" => FieldKind::Plain,
                        "member" => FieldKind::Member,
                        s if s.starts_with("nominal:") => FieldKind::Nominal(nominal::parse(s)?),
                        s if s.starts_with("payload:") => FieldKind::Payload(s["payload:".len()..].into()),
                        s => FieldKind::Integer(s.into()),
                    };
                    ensure!(
                        (kind == FieldKind::Member) == (record.representation == Representation::Union),
                        "unexpected union member"
                    );
                    let field = Field {
                        kind,
                        rust_type: (*rust_type).to_owned(),
                        offset: offset.parse()?,
                        bytes: bytes.parse()?,
                        align: align.parse()?,
                    };
                    ensure!(record.fields.insert((*name).into(), field).is_none(), "duplicate packed field");
                }
                ["use", key, field, op, a, b] => rows.push((*key, *field, *op, *a, *b)),
                ["plain", op, a, b] => {
                    plan.unchanged.insert((a.to_string(), b.to_string(), site_kind(op)));
                }
                _ => bail!("invalid packed inventory"),
            }
        }
        for record in foreign {
            ensure!(!plan.records.contains_key(record), "packed record {record} crosses a foreign ABI by value");
        }
        for (key, field, op, a, b) in rows {
            let Some(desc) = plan
                .records
                .get(key)
                .map(|r| r.fields.get(field).context("unrecognized packed field"))
                .transpose()?
                .filter(|desc| desc.wrapped())
            else {
                plan.unchanged.insert((a.to_owned(), b.to_owned(), site_kind(op)));
                continue;
            };
            ensure!(
                match desc.kind {
                    FieldKind::Member => matches!(op, "read" | "part" | "make"),
                    FieldKind::Integer(_) => matches!(op, "read" | "init" | "short" | "write" | "compound" | "indexed"),
                    FieldKind::Payload(_) | FieldKind::Nominal(_) => matches!(op, "read" | "init" | "short" | "write"),
                    FieldKind::Plain => false,
                },
                "unsupported packed {op} on {key}.{field}"
            );
            let (file, start) = at(src, a).context("expanded packed access")?;
            let (endfile, end) = at(src, b)?;
            ensure!(file == endfile && start < end, "invalid packed access span");
            plan.accesses.insert(Access { file, start, end, owner: key.into(), field: field.into(), op: op.into() });
        }
        Ok(plan)
    }
}

/// Bindings are generated Rust with no test-specific declarations. Use
/// the same field representation as translated consumers. The caller
/// compiles the result as metadata and checks its registry before use.
pub(crate) fn binding(id: &str, p: &Package, src: &Path, r: &Resolver<'_>) -> Result<(Value, String)> {
    let facts = r.packed(id, p, src, false)?;
    let plan = Plan::resolve(src, &Registry::new(), &facts)?;
    ensure!(
        !plan.declarations.is_empty()
            && plan.declarations.len() == plan.records.len()
            && plan
                .records
                .values()
                .all(|record| record.align == 1 && record.representation == Representation::Packed(1))
            && plan.ids.is_empty()
            && plan.rust_layout.is_empty()
            && plan.accesses.iter().all(
                |a| a.op == "read" && matches!(plan.records[&a.owner].fields[&a.field].kind, FieldKind::Integer(_))
            ),
        "unexpected packed binding inventory"
    );
    let mut dialect = String::new();
    let sites = edit::rewrite(src, "lib.rs", id, &BTreeSet::new(), &plan, Some(&mut dialect))?;
    ensure!(
        sites.len() == 1 && sites[0]["accesses"] == plan.accesses.len(),
        "unexpected field access in generated binding"
    );
    Ok((json!(plan.records), dialect))
}

pub fn apply(
    root: &Path,
    src: &Path,
    id: &str,
    p: &Package,
    labels: &BTreeMap<String, String>,
    resolver: &Resolver<'_>,
    forwarded: Option<&crate::forward::Applied>,
) -> Result<Value> {
    let stage = src.parent().context("missing packed stage")?;
    let incoming = imported(root, p.deps.iter().map(|k| labels[k].as_str()))?;
    let read = |test| resolver.packed(id, p, src, test);
    let mut plan = Plan::resolve(src, &incoming, &read(false)?)?;
    ensure!(!plan.records.is_empty(), "no active packed records");
    let (tests, scope) = TestScope::inspect(id, p, resolver, || read(true))?;
    let tests = tests.context("packed records require the original test graph")?;
    let other = Plan::resolve(src, &incoming, &tests)?;
    ensure!(
        plan.declarations == other.declarations
            && plan.records == other.records
            && plan.rust_layout == other.rust_layout
            && plan.ids == other.ids,
        "packed layouts differ under cfg(test)"
    );
    plan.accesses.extend(other.accesses);
    plan.unchanged.extend(other.unchanged);
    let direct = p.deps.iter().map(|d| ident(d)).collect();
    let sites = edit::rewrite(src, "lib.rs", id, &direct, &plan, None)?;
    let dispatch = resolver.check_overlay(Layer::Packed, id, p, src, &scope)?;
    if let Some(earlier) = forwarded {
        earlier.recheck(p, src, &dispatch)?;
    }
    crate::save_json(&stage.join("packed.json"), &json!(plan.records))?;
    let unions = plan
        .declarations
        .values()
        .filter(|k| plan.records[*k].representation == Representation::Union)
        .collect::<Vec<_>>();
    let uses_unions = plan
        .accesses
        .iter()
        .any(|a| matches!(plan.records[&a.owner].fields[&a.field].kind, FieldKind::Member | FieldKind::Payload(_)));
    let rule = if !uses_unions && unions.is_empty() { "packed integer records" } else { "C unions and packed records" };
    Ok(json!({"rule":rule,"classification":"experimental","unions":unions,
        "rust_layout":plan.rust_layout,"nominal_types":plan.ids.keys().collect::<Vec<_>>(),
        "records":plan.declarations.values().collect::<Vec<_>>(),"sites":sites,
        "verification":"rustc layout, size, alignment and offsets, original and rewritten graph in both modes",
        "limit":"Rewrites the field API in generated code. Every consumer must be checked. No foreign by-value ABI guarantee. The unsafe caller must ensure the value read is initialized and valid."}))
}

pub fn client(
    root: &Path,
    src: &Path,
    libraries: &[(&str, &str)],
    externs: &[String],
    search: &str,
    r: &Resolver<'_>,
) -> Result<Option<Value>> {
    let incoming = imported(root, libraries.iter().map(|(_, label)| *label))?;
    if incoming.is_empty() {
        return Ok(None);
    }
    let main = src.join("main.rs");
    let plan = Plan::resolve(src, &incoming, &r.client_packed(externs, search, &main)?)?;
    ensure!(plan.declarations.is_empty(), "packed client declarations need a library");
    let direct = libraries.iter().map(|(id, _)| (*id).into()).collect();
    let sites = edit::rewrite(src, "main.rs", "driver_compare", &direct, &plan, None)?;
    if !sites.is_empty() {
        crate::script::check_locations(src)?;
    }
    r.check_packed_client(externs, search, &main)?;
    Ok(Some(json!({"sites":sites,"sha256":crate::reports::digest(&main)?})))
}
