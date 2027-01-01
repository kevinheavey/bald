//! Lower a closed family of *const u8 cursors to positions in its one
//! borrowed slice. Keep the original loops, alignment, order of loads,
//! word comparisons and byte predicates. No raw pointer API escapes.
use crate::{graph::Package, resolve::Resolver, storage::at, test_scope::TestScope};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    cmp::Reverse,
    collections::{BTreeMap, BTreeSet},
    fs,
    ops::Range,
    path::{Path, PathBuf},
};

mod proof;
mod tail;
#[cfg(test)]
mod tests;
mod windows;

const TAG: &str = "word_cursor\t";
const BYTES: &str = "__bald_cursor_bytes";
type Extent = Range<usize>;

#[derive(PartialEq, Eq, Debug)]
struct Step {
    scope: String,
    op: String,
    span: Extent,
    args: Vec<Extent>,
}

type Records = BTreeMap<PathBuf, Vec<Step>>;

fn records(src: &Path, rows: &str) -> Result<Records> {
    observations(src, rows, TAG)
}

fn observations(src: &Path, rows: &str, tag: &str) -> Result<Records> {
    let mut files = Records::new();
    for row in rows.lines().filter_map(|s| s.strip_prefix(tag)) {
        let fields: Vec<_> = row.split('\t').collect();
        let [scope, op, start, end, rest @ ..] = fields.as_slice() else { bail!("truncated byte cursor observation") };
        let (file, lo) = at(src, start)?;
        let local = |s: &str| -> Result<usize> {
            let (f, offset) = at(src, s)?;
            ensure!(f == file, "cursor crosses files");
            Ok(offset)
        };
        let span = lo..local(end)?;
        let mut args = vec![];
        for pair in rest.chunks(2) {
            let [a, b] = pair else { bail!("missing cursor operand") };
            args.push(local(a)?..local(b)?);
        }
        files.entry(file).or_default().push(Step { scope: (*scope).into(), op: (*op).into(), span, args });
    }
    for steps in files.values_mut() {
        steps.sort_by_key(|s| (s.span.start, Reverse(s.span.end)));
        ensure!(steps.windows(2).all(|w| w[0].span != w[1].span && w[0].scope == w[1].scope), "repeated cursor site");
    }
    Ok(files)
}

struct Piece {
    span: Extent,
    text: String,
    // The outside insertion precedes an insertion at the same left
    // edge of a nested operand. No two edits can consume the same byte.
    outer: usize,
}

fn function<'a>(file: &'a syn::File, name: &Extent) -> Result<&'a syn::ItemFn> {
    let f = file
        .items
        .iter()
        .find_map(|item| match item {
            syn::Item::Fn(f) if f.sig.ident.span().byte_range() == *name => Some(f),
            _ => None,
        })
        .context("expected file-level byte cursor function")?;
    let sig = &f.sig;
    ensure!(
        sig.abi.is_none()
            && sig.constness.is_none()
            && sig.asyncness.is_none()
            && sig.variadic.is_none()
            && f.attrs.iter().all(|a| ["doc", "inline", "cold", "allow"].iter().any(|s| a.path().is_ident(s))),
        "special cursor attributes or calling convention"
    );
    Ok(f)
}

fn pieces(
    source: &str,
    file: &syn::File,
    step: &Step,
    scan: Option<&windows::Scan>,
    out: &mut Vec<Piece>,
) -> Result<()> {
    let at = &step.span;
    let text = source.get(at.clone()).context("invalid cursor position")?;
    ensure!(!text.is_empty(), "empty cursor expression");
    let mut piece = |span: Extent, text: String| {
        out.push(Piece { span, text, outer: at.len() });
    };
    let op = step.op.as_str();
    match (op, step.args.as_slice()) {
        ("input", [name]) => {
            let f = function(file, at)?;
            let arg = source.get(name.clone()).context("invalid input parameter")?;
            ensure!(
                f.sig.inputs.iter().any(|a| matches!(a, syn::FnArg::Typed(x)
                if matches!(x.pat.as_ref(), syn::Pat::Ident(p) if p.ident.span().byte_range() == *name
                    && p.by_ref.is_none() && p.mutability.is_none()))),
                "unknown cursor input"
            );
            let start = f.block.brace_token.span.open().byte_range().end;
            piece(start..start, format!(" let {BYTES} = {arg}; "));
        }
        ("helper", []) => {
            let f = function(file, at)?;
            ensure!(matches!(f.vis, syn::Visibility::Inherited), "exposed cursor helper");
            let start = f.sig.paren_token.span.open().byte_range().end;
            piece(start..start, format!("{BYTES}: &[::core::primitive::u8], "));
        }
        ("pointer", []) => {
            ensure!(
                matches!(syn::parse_str::<syn::Type>(text)?, syn::Type::Ptr(p)
                if p.const_token.is_some() && matches!(&*p.elem,syn::Type::Path(t) if t.path.is_ident("u8"))),
                "unexpected cursor type"
            );
            piece(at.clone(), "::core::primitive::usize".into());
        }
        ("call", [arg, _callee]) => {
            let e = syn::parse_str::<syn::ExprCall>(text)?;
            let start = at.start + e.paren_token.span.open().byte_range().end;
            ensure!(start <= arg.start && arg.end <= at.end, "invalid byte cursor call");
            piece(start..start, format!("{BYTES}, "));
        }
        ("zero", []) => piece(at.clone(), "0usize".into()),
        ("minimum", []) => {
            if scan.is_some() {
                piece(at.clone(), "::core::primitive::usize::min".into());
            }
        }
        ("add" | "sub" | "offset", [p, n]) => {
            ensure!(at.start <= p.start && p.end <= n.start && n.end < at.end, "invalid cursor step");
            // A defined pointer step stays within one allocation,
            // including one-past. Therefore the corresponding unsigned
            // offset never wraps. Keep the same single arithmetic op.
            let (method, tail) = match op {
                "add" => ("wrapping_add", false),
                "sub" => ("wrapping_sub", false),
                _ => match source.get(n.clone()).context("invalid offset")? {
                    "1" => ("wrapping_add", true),
                    "-1" => ("wrapping_sub", true),
                    _ => bail!("unsupported signed byte step"),
                },
            };
            piece(at.start..p.start, format!("::core::primitive::usize::{method}("));
            if tail {
                piece(p.end..at.end, ", 1)".into());
            } else {
                piece(p.end..n.start, ", ".into());
                piece(n.end..at.end, ")".into());
            }
        }
        ("word" | "unaligned" | "address" | "read", [p]) => {
            ensure!(at.start <= p.start && p.end <= at.end, "invalid cursor read");
            let (before, after) = match op {
                "word" if let Some(plan) = scan => (format!("self::{}({BYTES}, ", plan.reader), ")"),
                "read" if scan.is_some() => (format!("self::{}({BYTES}, ", windows::BYTE), ")"),
                "address" if scan.is_some_and(|s| s.difference.contains(&at.start)) => (String::new(), ""),
                // The x86-64 target loads one native word. The exact
                // byte window also works for the first unaligned word.
                "word" | "unaligned" => {
                    (format!("::core::primitive::usize::from_ne_bytes(*{BYTES}["), "..].first_chunk::<8>().unwrap())")
                }
                "address" => (format!("({BYTES}.as_ptr() as ::core::primitive::usize).wrapping_add("), ")"),
                _ => (format!("{BYTES}["), "]"),
            };
            piece(at.start..p.start, before);
            piece(p.end..at.end, after.into());
        }
        _ => bail!("invalid cursor operation {step:?}"),
    }
    Ok(())
}

struct Rendered {
    text: String,
    scan: Option<windows::Scan>,
}

fn render(source: &str, steps: &[Step]) -> Result<Rendered> {
    ensure!(!source.contains(BYTES), "reserved byte cursor name");
    let file = syn::parse_file(source)?;
    let mut scan = windows::plan(source, &file, steps);
    let mut parts = scan.as_mut().map(|s| std::mem::take(&mut s.extra)).unwrap_or_default();
    for step in steps {
        pieces(source, &file, step, scan.as_ref(), &mut parts)?;
    }
    parts.sort_by_key(|p| (p.span.start, p.span.end, Reverse(p.outer)));
    let mut out = String::new();
    let mut pos = 0;
    for part in parts {
        let old = source.get(part.span.clone()).context("bad byte cursor syntax")?;
        ensure!(!old.contains(['!', '#']), "macro or attribute at a cursor boundary");
        out.push_str(source.get(pos..part.span.start).context("overlapping cursor edits")?);
        out.push_str(&part.text);
        pos = part.span.end;
    }
    out.push_str(&source[pos..]);
    syn::parse_file(&out)?;
    Ok(Rendered { text: out, scan })
}

pub struct Plan {
    stage: (PathBuf, String),
    pub report: Value,
    proofs: Vec<proof::Read>,
    tails: Vec<tail::Tail>,
}

impl Plan {
    pub fn publish(self, src: &Path, id: &str) -> Result<Value> {
        ensure!(src == self.stage.0 && id == self.stage.1, "mismatched byte cursor stage");
        proof::publish(&self.proofs, src, id)?;
        tail::publish(&self.tails, src, id)?;
        Ok(self.report)
    }
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, previous: &str) -> Result<Option<Plan>> {
    if !previous.lines().any(|line| line.starts_with(TAG) || line.starts_with(tail::TAG)) {
        return Ok(None);
    }
    let rows = r.discover_mode(id, p, src, p.test)?;
    let selected = records(src, &rows)?;
    if selected.is_empty() && !rows.lines().any(|l| l.starts_with(tail::TAG)) {
        return Ok(None);
    }
    let (other, _) = TestScope::inspect(id, p, r, || r.discover_mode(id, p, src, !p.test))?;
    let other = other.context("byte cursors require both Rust configurations")?;
    ensure!(records(src, &other)? == selected, "different byte cursor computations under cfg(test)");
    let (ordinary, tests) = if p.test { (&other, &rows) } else { (&rows, &other) };
    let tails = tail::prepare(src, ordinary, tests, &selected)?;
    if selected.is_empty() && tails.is_empty() {
        return Ok(None);
    }
    crate::script::check_staged_locations(src, id, p, r)?;
    let mut files = vec![];
    let mut proofs = vec![];
    for (path, steps) in selected {
        let source = fs::read_to_string(&path)?;
        let after = render(&source, &steps)?;
        if let Some(read) = proof::prepare(src, &path, &steps, (&source, &after), id, p, r)? {
            proofs.push(read);
        } else {
            ensure!(after.scan.is_none(), "byte search scan has no selected proof input");
        }
        let mut counts = BTreeMap::new();
        let mut functions = BTreeSet::new();
        for s in &steps {
            *counts.entry(&s.op).or_insert(0) += 1;
            if matches!(s.op.as_str(), "helper" | "input") {
                functions.insert(&source[s.span.clone()]);
            }
        }
        files.push(json!({"file":path.strip_prefix(src)?, "functions":functions, "operations":counts}));
        fs::write(path, after.text)?;
    }
    for item in &tails {
        item.write(src)?;
    }
    for test in [false, true] {
        r.check_lints(id, p, src, test)?;
        let after = r.discover_mode(id, p, src, test)?;
        ensure!(records(src, &after)?.is_empty(), "residual raw word cursors");
        let rest = observations(src, &after, tail::TAG)?;
        ensure!(tails.iter().all(|item| !rest.contains_key(&item.parent)), "residual raw scalar tail");
    }
    let report = json!({
        "rule":"immutable byte cursors",
        "classification":"experimental",
        "files":files,
        "native_reads":proofs.iter().map(proof::Read::report).collect::<Vec<_>>(),
        "scalar_tails":tails.iter().map(tail::Tail::report).collect::<Vec<_>>(),
        "verification":"Rustc checked one slice origin and the closed private pointer uses in both configurations. The original loops retain their alignment, native word loads and scalar tails.",
        "limit":"Defined pointer steps within the borrowed allocation on x86-64. No transformation of public pointer interfaces, writes or vector loads. Check the Rattle verdict separately."
    });
    Ok(Some(Plan { stage: (src.into(), id.into()), report, proofs, tails }))
}
