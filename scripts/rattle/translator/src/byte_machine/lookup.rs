//! A second recognizer for a nested, local edge lookup over the same
//! tables. Its safe signature, considered in isolation, admits arbitrary
//! indices. Keep the unchecked load, inlining it only in the two closed
//! loops that give it its bound. rustc checks resolution on both sides.
//! No annotation restricts the callers of the public validator.
use super::{
    Package, Resolver,
    automaton::Tables,
    syntax::{function, init, name, parameter, same},
};
use anyhow::{Context, Result, ensure};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    ops::Range,
    path::Path,
};
use syn::{Expr, Item, ItemFn, Pat, Stmt, spanned::Spanned};

type Names = BTreeMap<&'static str, String>;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Load {
    outer: usize,
    owner: usize,
    at: usize,
    table: usize,
    edge: bool,
}

fn loads(file: &Path, rows: &str) -> Result<BTreeSet<Load>> {
    let mut set = BTreeSet::new();
    let prefix = format!("{}:", file.display());
    let pos = |s: &str| -> Result<usize> { Ok(s.strip_prefix(&prefix).context("nonlocal byte lookup")?.parse()?) };
    for line in rows.lines().filter_map(|l| l.strip_prefix("byte_lookup\t")) {
        let fields = line.split('\t').collect::<Vec<_>>();
        let [kind, outer, owner, at, table] = fields.as_slice() else { anyhow::bail!("invalid byte lookup") };
        if !outer.starts_with(&prefix) {
            continue;
        }
        let edge = match *kind {
            "class" => false,
            "edge" => true,
            _ => anyhow::bail!("unknown lookup"),
        };
        ensure!(
            set.insert(Load { outer: pos(outer)?, owner: pos(owner)?, at: pos(at)?, table: pos(table)?, edge }),
            "duplicate byte load"
        );
    }
    Ok(set)
}

fn uses(file: &Path, rows: &str, step: usize) -> Result<BTreeSet<usize>> {
    let prefix = format!("use\t{}:{step}\t", file.display());
    let path = format!("{}:", file.display());
    let mut out = BTreeSet::new();
    for site in rows.lines().filter_map(|line| line.strip_prefix(&prefix)) {
        let pos = site.strip_prefix(&path).and_then(|x| x.split_once('\t')).context("nonlocal transition use")?.0;
        ensure!(out.insert(pos.parse()?), "repeated transition use");
    }
    Ok(out)
}

fn nested(outer: &ItemFn) -> impl Iterator<Item = &ItemFn> {
    outer.block.stmts.iter().filter_map(|stmt| match stmt {
        Stmt::Item(Item::Fn(f)) => Some(f),
        _ => None,
    })
}

struct Call {
    owner: usize,
    span: Range<usize>,
}

// The two arguments are Copy locals, already evaluated and named just as
// in the helper. There is no substitution, new borrow or dropped value.
fn call(f: &ItemFn, names: &mut Names, start: &str) -> Option<Call> {
    let local = |e: &Expr, key: &str| matches!(e, Expr::Path(p) if p.path.is_ident(key));
    let Stmt::Local(initial) = f.block.stmts.first()? else { return None };
    if !matches!(&initial.pat, Pat::Ident(p) if p.mutability.is_some() && p.ident == names["row"])
        || !local(init(initial)?, start)
    {
        return None;
    }
    let mut found = None;
    for stmt in &f.block.stmts {
        let Stmt::Expr(e, _) = stmt else { continue };
        let (invoke, kind, index_key, index) = match e {
            Expr::While(w) => {
                let [Stmt::Local(b), Stmt::Expr(Expr::If(branch), _), invoke, ..] = w.body.stmts.as_slice() else {
                    return None;
                };
                if !matches!(branch.then_branch.stmts.last()?, Stmt::Expr(Expr::Continue(_), _))
                    || name(&b.pat)? != names["arg"]
                {
                    return None;
                }
                let Expr::Index(get) = init(b)? else { return None };
                let ident =
                    |v: &Expr| if let Expr::Path(p) = v { p.path.get_ident().map(ToString::to_string) } else { None };
                names.insert("bytes", ident(&get.expr)?);
                (invoke, "fast", "fast_i", ident(&get.index)?)
            }
            Expr::ForLoop(w) => {
                let Pat::Tuple(pat) = &*w.pat else { return None };
                let Pat::Reference(b) = pat.elems.last()? else { return None };
                if pat.elems.len() != 2 || name(&b.pat)? != names["arg"] {
                    return None;
                }
                (w.body.stmts.first()?, "slow", "slow_i", name(pat.elems.first()?)?)
            }
            _ => continue,
        };
        let Stmt::Expr(Expr::Assign(update), Some(_)) = invoke else { return None };
        if !local(&update.left, &names["row"])
            || found.is_some()
            || names.insert(kind, f.sig.ident.to_string()).is_some()
        {
            return None;
        }
        names.insert(index_key, index);
        found = Some(Call { owner: f.sig.ident.span().byte_range().start, span: update.right.span().byte_range() });
    }
    found
}

pub(super) struct Validation {
    pub original: String,
    pub edited: String,
    expected: BTreeSet<Load>,
    pub outer: usize,
    step: usize,
    prior: BTreeSet<Load>,
    calls: BTreeSet<usize>,
}

pub(super) fn recognize(
    text: &str,
    file: &syn::File,
    path: &Path,
    rows: &str,
    ids: [usize; 2],
    tables: &Tables,
    names: &mut Names,
) -> Result<Option<Validation>> {
    let prior = loads(path, rows)?.into_iter().filter(|l| l.table == ids[usize::from(l.edge)]).collect::<BTreeSet<_>>();
    let mut iter = prior.iter();
    let (Some(class), Some(edge), None) = (iter.next(), iter.next(), iter.next()) else { return Ok(None) };
    if class.edge
        || !edge.edge
        || class.outer != edge.outer
        || class.owner != edge.owner
        || ids.iter().any(|i| *i >= class.outer)
    {
        return Ok(None);
    }
    let Some(outer) = function(file, class.outer) else { return Ok(None) };
    let Some(step) = nested(outer).find(|f| f.sig.ident.span().byte_range().start == class.owner) else {
        return Ok(None);
    };
    let Some(args) = step.sig.inputs.iter().map(parameter).collect::<Option<Vec<_>>>() else { return Ok(None) };
    let [state, byte] = args.as_slice() else { return Ok(None) };
    let [Stmt::Local(local), _] = step.block.stmts.as_slice() else { return Ok(None) };
    let Some(tag) = name(&local.pat) else { return Ok(None) };
    let helper = &step.sig.ident;
    if !same(
        &text[step.span().byte_range()],
        &format!(
            "fn {helper}({state}:usize, {byte}:u8) -> usize {{
         let {tag} = {}[{byte} as usize];
         unsafe {{ *{}.get_unchecked({state} + {tag} as usize) as usize }}
    }}",
            names["classes"], names["table"]
        ),
    )? {
        return Ok(None);
    }
    let calls = uses(path, rows, class.owner)?;
    ensure!(calls.len() == 2, "byte lookup must have exactly two local calls");
    let mut extra =
        Names::from([("arg", byte.clone()), ("row", state.clone()), ("validator", outer.sig.ident.to_string())]);
    let mut work = vec![];
    for f in nested(outer) {
        if calls.range(f.block.span().byte_range()).next().is_none() {
            continue;
        }
        let Some(site) = call(f, &mut extra, &names["lead"]) else { return Ok(None) };
        if !same(&text[site.span.clone()], &format!("{helper}({state}, {byte})"))? {
            return Ok(None);
        }
        work.push(site);
    }
    let start = outer.span().byte_range().start;
    let mut edited = text[outer.span().byte_range()].to_owned();
    let original = edited.clone();
    let helper_span = step.span().byte_range();
    if work.len() != 2
        || work[1].span.end > helper_span.start
        || work.iter().map(|e| e.span.start).collect::<BTreeSet<_>>() != calls
    {
        return Ok(None);
    }
    let body = step.block.span().byte_range();
    let mut expected = BTreeSet::new();
    let mut shift = 0;
    for site in &work {
        for before in &prior {
            ensure!(body.contains(&before.at), "table references outside lookup");
            expected.insert(Load {
                owner: site.owner + shift,
                at: site.span.start + shift + (before.at - body.start),
                ..before.clone()
            });
        }
        shift += body.len().checked_sub(site.span.len()).context("unusually long byte call")?;
    }
    // Keep block scope, evaluation order and the original safety comment.
    edited.replace_range(helper_span.start - start..helper_span.end - start, "");
    for site in work.iter().rev() {
        edited.replace_range(site.span.start - start..site.span.end - start, &text[body.clone()]);
    }
    let max = tables.transitions.iter().copied().max().context("empty transition table")?.max(tables.accept);
    let offset = *tables.classes.iter().max().unwrap();
    ensure!(usize::from(max) + usize::from(offset) < tables.transitions.len(), "unchecked lookup outside the table");
    names.extend(extra);
    names.insert("max", max.to_string());
    names.insert("offset", offset.to_string());
    names.insert("length", tables.transitions.len().to_string());
    Ok(Some(Validation { outer: class.outer, step: class.owner, original, edited, prior, expected, calls }))
}

impl Validation {
    pub fn verify(&self, src: &Path, path: &Path, id: &str, p: &Package, r: &Resolver<'_>, test: &str) -> Result<()> {
        let in_outer = |x: &Load| x.outer == self.outer;
        ensure!(
            loads(path, test)?.into_iter().filter(in_outer).collect::<BTreeSet<_>>() == self.prior
                && uses(path, test, self.step)? == self.calls,
            "lookup differs by configuration"
        );
        let temp = tempfile::tempdir()?;
        let copy = temp.path().join("src");
        crate::emit::copy(src, &copy)?;
        let dest = copy.join(path.strip_prefix(src)?);
        let before = fs::read_to_string(path)?;
        ensure!(before.matches(&self.original).count() == 1, "ambiguous table validator");
        fs::write(&dest, before.replace(&self.original, &self.edited))?;
        for mode in [false, true] {
            let rows = r.discover_mode(id, p, &copy, mode)?;
            let post = loads(&dest, &rows)?.into_iter().filter(in_outer).collect::<BTreeSet<_>>();
            ensure!(post == self.expected, "inlining changed a byte table or selected method");
        }
        Ok(())
    }
}
