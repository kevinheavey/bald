//! Derive constant tables from *resolved* Rust subtrait implementations.
//! A reader may move to a fresh supertrait only if rustc observes the
//! same use sites and type arguments, and evaluates every cell to the
//! original bits after the change. All evidence is configuration-specific.
use super::*;
use syn::spanned::Spanned;

#[derive(Clone, Default, PartialEq, Eq)]
struct Table {
    file: PathBuf,
    pos: usize,
    owner: String,
    count: usize,
    rows: Rows,
}
type Rows = BTreeMap<String, BTreeMap<String, (String, u128)>>;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Read {
    file: PathBuf,
    start: usize,
    end: usize,
    field: String,
    owner: String,
    ty: String,
    args: String,
    qualified: bool,
}

#[derive(Default)]
struct Facts {
    tables: BTreeMap<String, Table>,
    reads: Vec<Read>,
    imports: Vec<imports::Original>,
}

fn facts(src: &Path, data: &str) -> Result<Facts> {
    let mut out = Facts::default();
    let mut done = false;
    for l in data.lines().filter(|s| s.starts_with("finite_")) {
        ensure!(!done, "trailing integer observations");
        match l.split('\t').collect::<Vec<_>>().as_slice() {
            ["finite_complete"] => done = true,
            ["finite_import", owner, a, b, c, d, status] => {
                out.imports.push(imports::Original::parse(src, owner, [a, b, c, d], status)?);
            }
            ["finite_foreign_impl", tr] => bail!("local implementation of a changed integer trait {tr}"),
            ["finite_trait", key, site, owner, n] => {
                let (file, pos) = at(src, site)?;
                let table = Table { file, pos, owner: owner.to_string(), count: n.parse()?, ..Default::default() };
                ensure!(
                    table.count > 0 && out.tables.insert(key.to_string(), table).is_none(),
                    "ambiguous integer domain {key}"
                );
            }
            ["finite_value", key, path, field, ty, bits] => {
                let table = out.tables.get_mut(*key).context("integer without a domain")?;
                let row = table.rows.entry(path.to_string()).or_default();
                ensure!(
                    row.insert(field.to_string(), (ty.to_string(), bits.parse()?)).is_none(),
                    "duplicate integer value {path}::{field}"
                );
            }
            ["finite_read", field, owner, a, b, ty, args, kind] => {
                let (file, start) = at(src, a)?;
                let (other, end) = at(src, b)?;
                ensure!(
                    file == other && start < end && matches!(*kind, "param" | "qualified"),
                    "invalid client integer read"
                );
                out.reads.push(Read {
                    file,
                    start,
                    end,
                    field: field.to_string(),
                    owner: owner.to_string(),
                    ty: ty.to_string(),
                    args: args.to_string(),
                    qualified: *kind == "qualified",
                });
            }
            _ => bail!("unknown client integer fact"),
        }
    }
    ensure!(done && out.tables.values().all(|t| t.count == t.rows.len()), "incomplete integer domain");
    out.reads.sort();
    Ok(out)
}

// This translator targets x86_64 Linux. Sign-extend the exact value, not
// the printed name of a type alias. Rust also accepts the minimum i128.
fn literal(ty: &str, bits: u128) -> Result<String> {
    let width = match ty {
        "i8" | "u8" => 8,
        "i16" | "u16" => 16,
        "i32" | "u32" => 32,
        "i64" | "u64" | "usize" | "isize" => 64,
        "i128" | "u128" => 128,
        _ => bail!("unsupported integer width {ty}"),
    };
    ensure!(width == 128 || bits < (1u128 << width), "out-of-range integer bits");
    let value = if ty.starts_with('i') {
        let shift = 128 - width;
        (((bits << shift) as i128) >> shift).to_string()
    } else {
        bits.to_string()
    };
    Ok(format!("{value}_{ty}"))
}

fn bound(src: &Path, changes: &mut Edits, key: &str, t: &Table, name: &str) -> Result<()> {
    let text = fs::read_to_string(&t.file)?;
    let unit = syn::parse_file(&text)?;
    let item = unit
        .items
        .iter()
        .find_map(|i| match i {
            syn::Item::Trait(v) if v.ident.span().byte_range().start == t.pos => Some(v),
            _ => None,
        })
        .context("integer domain must be a direct trait declaration")?;
    ensure!(
        item.generics.params.is_empty()
            && key.rsplit("::").next().is_some_and(|s| item.ident == s)
            && !item.supertraits.trailing_punct(),
        "unexpected trait bound for {key}"
    );
    let at = item.supertraits.last().context("missing integer supertrait")?.span().byte_range().end;
    changes.push(src, &t.file, at..at, format!(" + crate::{name}"), key, "integer supertrait")
}

fn path(p: &Package, canonical: &str) -> Result<String> {
    let (owner, suffix) = canonical.split_once("::").context("missing integer dependency name")?;
    let dep = p
        .deps
        .iter()
        .find(|dep| crate::graph::ident(dep) == owner)
        .with_context(|| format!("no direct dependency for integer type {canonical}"))?;
    let result = format!("::{}::{suffix}", p.extern_name(dep));
    let parsed = syn::parse_str::<syn::Path>(&result)?;
    ensure!(parsed.segments.iter().all(|s| s.arguments.is_empty()), "expected concrete exported integer path");
    Ok(result)
}

#[derive(Default)]
pub(super) struct Checked {
    pub(super) imports: imports::Inventory,
    modes: usize,
    tables: BTreeMap<String, Rows>,
    reads: [Vec<Read>; 2],
    targets: BTreeSet<String>,
}

fn table(
    p: &Package,
    id: &str,
    fields: &mut Fields,
    key: &str,
    t: &Table,
    checked: &mut Checked,
) -> Result<(String, String)> {
    use std::fmt::Write;
    let tr = format!("__BaldConstants{}", &digest_bytes(key.as_bytes())[..16]);
    let carrier = format!("{id}::{tr}");
    let mut body = format!("\n#[doc(hidden)]\npub trait {tr} {{\n");
    let mut columns = BTreeMap::new();
    for (field, m) in fields.iter_mut().filter(|(_, m)| m.owner == t.owner) {
        ensure!(m.carrier.is_none(), "multiple integer domains for {field}");
        writeln!(body, "    const {}: {};", m.name, m.ty)?;
        columns.insert(field.clone(), (m.name.clone(), m.ty.clone()));
        m.carrier = Some(carrier.clone());
    }
    ensure!(!columns.is_empty(), "no integer fields in {key}");
    body.push_str("}\n");
    let expected = checked.tables.entry(carrier.clone()).or_default();
    for (ty, row) in &t.rows {
        let spelling = path(p, ty.strip_prefix("::").context("relative integer path")?)?;
        writeln!(body, "impl {tr} for {spelling} {{")?;
        ensure!(row.keys().eq(columns.keys()), "incomplete integer values for {ty}");
        for (field, (width, bits)) in row {
            let (name, decl) = &columns[field];
            ensure!(decl == width, "integer type mismatch for {field}");
            let value = literal(width, *bits)?;
            writeln!(body, "    const {name}: {width} = {value};")?;
            expected.entry(ty.clone()).or_default().insert(format!("{carrier}::{name}"), (width.clone(), *bits));
        }
        body.push_str("}\n");
    }
    Ok((tr, body))
}

pub(super) fn plan(
    src: &Path,
    id: &str,
    p: &Package,
    fields: &mut Fields,
    edits: &mut Edits,
    data: (String, Option<String>),
) -> Result<Checked> {
    let (library, tests) = data;
    let library = facts(src, &library)?;
    let tests = tests.map(|data| facts(src, &data)).transpose()?;
    if let Some(tests) = &tests {
        ensure!(library.tables == tests.tables, "integer domains differ for tests");
    } else {
        ensure!(library.tables.is_empty(), "new finite integer domains must be defined in a checked library");
    }
    let mut checked = Checked { modes: 1 + usize::from(tests.is_some()), ..Default::default() };
    let mut extra = BTreeMap::<PathBuf, String>::new();
    for (key, t) in &library.tables {
        if fields.values().any(|m| m.owner == t.owner && m.carrier.is_some()) {
            continue;
        }
        let (name, body) = table(p, id, fields, key, t, &mut checked)?;
        bound(src, edits, key, t, &name)?;
        extra.entry(src.join("lib.rs")).or_default().push_str(&body);
    }
    let mut imports = BTreeMap::new();
    for (mode, context) in std::iter::once(library).chain(tests).enumerate() {
        for original in context.imports {
            checked.imports.add(src, mode, original, edits)?;
        }
        for mut read in context.reads {
            let member = fields.get(&read.field).context("unknown calculated integer")?;
            let carrier =
                member.carrier.as_deref().with_context(|| format!("no finite integer domain for {}", read.field))?;
            ensure!(read.ty == member.ty, "client integer type mismatch");
            if read.qualified {
                let import = if let Some(local) = carrier.strip_prefix(&format!("{id}::")) {
                    format!("crate::{local}")
                } else {
                    path(p, carrier)?
                };
                imports.entry((read.file.clone(), import)).or_insert(mode);
            }
            read.field = format!("{carrier}::{}", member.name);
            checked.reads[mode].push(read);
        }
    }
    for ((file, import), mode) in imports {
        let cfg = if mode == 1 { "#[cfg(test)]\n" } else { "" };
        extra.entry(file).or_default().push_str(&format!("\n{cfg}use {import} as _;\n"));
    }
    for (file, body) in extra {
        let pos = fs::read_to_string(&file)?.len();
        edits.push(src, &file, pos..pos, body, id, "compile-time integers")?;
    }
    for reads in &mut checked.reads {
        for r in reads.iter_mut() {
            let span = edits.position(src, &r.file, r.start..r.end)?;
            (r.start, r.end) = (span.start, span.end);
        }
        reads.sort();
    }
    for member in fields.values() {
        if let Some(carrier) = &member.carrier {
            checked.targets.insert(format!("{carrier}::{}", member.name));
        }
    }
    Ok(checked)
}

impl Checked {
    pub(super) fn verify(&self, src: &Path, inspect: impl Fn(bool, &str) -> Result<String>) -> Result<Value> {
        let targets = self.targets.iter().cloned().collect::<Vec<_>>().join("\n");
        if !targets.is_empty() {
            for (index, wanted) in self.reads.iter().take(self.modes).enumerate() {
                let actual = facts(src, &inspect(index == 1, &targets)?)?;
                let local = actual
                    .tables
                    .into_iter()
                    .filter(|(tr, table)| tr == &table.owner)
                    .map(|(tr, t)| (tr, t.rows))
                    .collect::<BTreeMap<_, _>>();
                ensure!(self.tables == local, "generated integer table failed constant evaluation or changed values");
                ensure!(
                    wanted == &actual.reads,
                    "integer reads changed in mode {index} ({} original, {} generated)",
                    wanted.len(),
                    actual.reads.len()
                );
            }
        }
        Ok(json!({"cells":self.tables.values().flat_map(|t|t.values()).map(|r|r.len()).sum::<usize>(),
            "library_reads":self.reads[0].len(),"test_reads":(self.modes==2).then(||self.reads[1].len())}))
    }
}
