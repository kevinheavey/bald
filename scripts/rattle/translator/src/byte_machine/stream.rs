//! Iterator over a single borrowed byte field. Record the exact prefix
//! scan and both typed reader calls before and after moving the impl. The
//! count proof uses the original fast loop, including its checked suffix.
use super::{
    reader::Names,
    replacement::Replacement,
    syntax::{init, name, same},
};
use crate::checked_edits::Edits;
use anyhow::{Context, Result, ensure};
use std::{collections::BTreeMap, ops::Range, path::Path};
use syn::{Expr, ImplItem, ImplItemFn, Item, ItemImpl, Local, Pat, Stmt, Type, spanned::Spanned};

#[derive(Debug, PartialEq, Eq)]
struct Call {
    method: usize,
    at: usize,
    field: String,
    stream: String,
    scanner: Option<String>,
}
type Calls = BTreeMap<String, Call>;

fn calls(rows: &str, file: &Path, scope: Range<usize>, single: usize, item: usize) -> Result<Calls> {
    let mut found = Calls::new();
    let prefix = format!("{}:", file.display());
    let site = |s: &str| s.strip_prefix(&prefix).and_then(|s| s.parse::<usize>().ok());
    for row in rows.lines().filter_map(|l| l.strip_prefix("byte_cursor\t")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        let [kind, owner, at, def, callee, receiver, field] = fields.as_slice() else {
            anyhow::bail!("invalid byte cursor")
        };
        let Some(method) = site(owner).filter(|p| scope.contains(p)) else { continue };
        let at = site(at).filter(|p| scope.contains(p)).context("nonlocal byte iterator call")?;
        let scanner = match *kind {
            "single" if site(def) == Some(single) => None,
            "item" if site(def) == Some(item) => None,
            "prefix" => Some((*callee).to_owned()),
            "single" | "item" => continue,
            _ => anyhow::bail!("unknown byte iterator role"),
        };
        let call = Call {
            method: method - scope.start,
            at: at - scope.start,
            field: (*field).to_owned(),
            stream: (*receiver).to_owned(),
            scanner,
        };
        ensure!(found.insert((*kind).to_owned(), call).is_none(), "ambiguous byte iterator call");
    }
    Ok(found)
}

pub(super) struct Stream {
    original: String,
    scope: Range<usize>,
    evidence: Calls,
    insertion: usize,
    start: usize,
    next: usize,
}

fn pair(s: &Stmt) -> Option<(String, String)> {
    let Stmt::Local(l) = s else { return None };
    let Pat::Tuple(p) = &l.pat else { return None };
    (p.elems.len() == 2).then_some((name(p.elems.first()?)?, name(p.elems.last()?)?))
}

fn call(l: &Local) -> Option<&syn::ExprCall> {
    let Expr::Call(c) = init(l)? else { return None };
    Some(c)
}

struct Shape<'a> {
    next: &'a ImplItemFn,
    count: &'a ImplItemFn,
    after_type: usize,
    roles: Names,
}

fn shape(i: &ItemImpl) -> Option<Shape<'_>> {
    let [ImplItem::Type(item), ImplItem::Fn(next), ImplItem::Fn(count)] = i.items.as_slice() else { return None };
    if item.ident != "Item" || next.sig.ident != "next" || count.sig.ident != "count" {
        return None;
    }
    let Type::Path(receiver) = &*i.self_ty else { return None };
    let stream = receiver.path.segments.first()?.ident.to_string();
    let life = i.generics.lifetimes().next()?.lifetime.ident.to_string();
    let [read, _, _, _] = next.block.stmts.as_slice() else { return None };
    let (out, next_size) = pair(read)?;
    let [Stmt::Local(total), Stmt::Expr(Expr::Loop(body), None)] = count.block.stmts.as_slice() else { return None };
    let [Stmt::Expr(Expr::Match(m), None), unit, Stmt::Expr(Expr::If(_), None)] = body.body.stmts.as_slice() else {
        return None;
    };
    let [fast, _] = m.arms.as_slice() else { return None };
    let Pat::Slice(guard) = &fast.pat else { return None };
    let Expr::Block(b) = &*fast.body else { return None };
    let [Stmt::Local(many), _, _] = b.block.stmts.as_slice() else { return None };
    let Expr::Path(p) = &*call(many)?.func else { return None };
    if p.path.segments.len() != 2 {
        return None;
    }
    let Expr::Field(field) = &*m.expr else { return None };
    let syn::Member::Named(field) = &field.member else { return None };
    let (item_name, advance) = pair(unit)?;
    let roles = Names::from([
        ("field", field.to_string()),
        ("life", life),
        ("stream", stream),
        ("item", item_name),
        ("out", out),
        ("next_size", next_size),
        ("advance", advance),
        ("total", name(&total.pat)?),
        ("left", name(guard.elems.first()?)?),
        ("right", name(guard.elems.iter().nth(1)?)?),
        ("scan", p.path.segments.last()?.ident.to_string()),
        ("many", name(&many.pat)?),
        ("source", p.path.segments.first()?.ident.to_string()),
    ]);
    Some(Shape { next, count, roles, after_type: item.span().byte_range().end })
}

fn matches_impl(text: &str, i: &ItemImpl, shape: &Shape<'_>, names: &Names) -> Result<bool> {
    let s = &shape.roles;
    let (bs, life, ty) = (&s["field"], &s["life"], &s["stream"]);
    let (ch, take) = (&s["out"], &s["next_size"]);
    let (a, b, scan, n) = (&s["left"], &s["right"], &s["scan"], &s["many"]);
    let total = &s["total"];
    let (piece, size) = (&s["item"], &s["advance"]);
    let [Stmt::Local(init), Stmt::Expr(Expr::Loop(body), _)] = shape.count.block.stmts.as_slice() else {
        return Ok(false);
    };
    let [head, unit, tail] = body.body.stmts.as_slice() else { return Ok(false) };
    let header = i.span().byte_range().start..shape.after_type;
    let before = shape.count.span().byte_range().start..init.span().byte_range().start;
    // Use complete token comparisons for both signatures and each
    // update. Do not manufacture a different iterator or scanner.
    Ok(same(
        &format!("{}}}", &text[header]),
        &format!("impl<'{life}> Iterator for {ty}<'{life}> {{type Item = char;}}"),
    )? && same(
        &text[shape.next.span().byte_range()],
        &format!(
            "#[inline] fn next(&mut self) -> Option<char> {{
                let ({ch},{take}) = {}(self.{bs});
                if {take} == 0 {{ return None; }}
                self.{bs} = &self.{bs}[{take}..]; Some({ch})
            }}",
            names["lossy"]
        ),
    )? && same(&format!("{}}}", &text[before]), "#[inline] fn count(mut self)->usize {}")?
        && same(&text[init.span().byte_range()], &format!("let mut {total}=0;"))?
        && body.label.is_none()
        && body.attrs.is_empty()
        && same(
            &text[head.span().byte_range()],
            &format!(
                "match self.{bs} {{
                [{a},{b},..] if *{a}<=127 && *{b}<=127 => {{
                    let {n}={}::{scan}(self.{bs});
                    {total}+={n}; self.{bs}=&self.{bs}[{n}..];
                }}
                _=>(),
            }}",
                s["source"]
            ),
        )?
        && same(&text[unit.span().byte_range()], &format!("let ({piece},{size})={}(self.{bs});", names["caller"]))?
        && same(
            &text[tail.span().byte_range()],
            &format!("if {size} == 0 {{ return {total}; }} else {{ {total} += 1; self.{bs}=&self.{bs}[{size}..]; }}"),
        )?)
}

pub(super) fn recognize(
    text: &str,
    tree: &syn::File,
    file: &Path,
    rows: &str,
    replacement: &Replacement,
    names: &mut Names,
) -> Result<Option<Stream>> {
    let mut found = None;
    for item in &tree.items {
        let Item::Impl(i) = item else { continue };
        let Some(parts) = shape(i) else { continue };
        let scope = i.span().byte_range();
        let start = replacement.callee;
        let next = replacement.definition;
        let evidence = calls(rows, file, scope.clone(), start, next)?;
        if evidence.len() != 3 || !matches_impl(text, i, &parts, names)? {
            continue;
        }
        let field = &parts.roles["field"];
        let item_at = parts.next.sig.ident.span().byte_range().start - scope.start;
        let loop_at = parts.count.sig.ident.span().byte_range().start - scope.start;
        if !evidence.values().all(|call| &call.field == field && call.stream == evidence["item"].stream)
            || evidence["single"].method != loop_at
            || evidence["prefix"].method != loop_at
            || evidence["item"].method != item_at
        {
            continue;
        }
        ensure!(found.is_none(), "ambiguous byte iterator");
        let insertion = parts.after_type - scope.start;
        let original = text[scope.clone()].to_owned();
        ensure!(parts.roles.keys().all(|name| !names.contains_key(name)), "iterator binding collision");
        names.extend(parts.roles);
        found = Some(Stream { original, scope, evidence, insertion, start, next });
    }
    Ok(found)
}

impl Stream {
    pub fn emit(&self, out: &mut String, id: &str, names: &Names, contracts: bool) {
        let stream = &names["stream"];
        let module = &names["source"];
        let field = &names["field"];
        out.push_str(&format!("use super::{{{stream}, {module}}};\n"));
        if contracts {
            out.push_str(&format!("ghost {{ from Rattle.{id}.specs.ByteMachine use Consumes }};\n"));
            out.push_str("ghost { from Rattle.core.specs.Traits.Iterator use Lifted };\n");
        }
        let (before, after) = self.original.split_at(self.insertion);
        out.push_str(before);
        if contracts {
            out.push_str(&format!(
                "\n    ghost next_gives = {{ Lifted (λ before result after. Consumes before.{field}.now result after.{field}.now) }};"
            ));
        }
        out.push_str(after);
        out.push('\n');
    }

    pub fn consume(&self, edits: &mut Edits, src: &Path, file: &Path, code: &str, name: &str) -> Result<()> {
        ensure!(code.matches(&self.original).count() == 1, "changed byte iterator");
        let start = code.find(&self.original).unwrap();
        let replacement = "\n".repeat(self.original.matches('\n').count());
        edits.push(
            src,
            file,
            start..start + self.original.len(),
            replacement,
            name,
            "move byte iterator and prove consumption",
        )
    }

    pub fn verify(
        &self,
        path: &Path,
        rows: &str,
        moved: Option<(&str, usize, usize)>,
        dispatch: Option<&super::validation::dispatch::Dispatch>,
    ) -> Result<()> {
        let (span, base, next) = match moved {
            None => (self.scope.clone(), self.start, self.next),
            Some((code, start, next)) => {
                let at = code.find(&self.original).context("missing byte iterator")?;
                (at..at + self.original.len(), start, next)
            }
        };
        let mut observed = calls(rows, path, span, base, next)?;
        if let Some(old) = &self.evidence["prefix"].scanner
            && let Some(new) = dispatch.and_then(|d| d.relocated(old))
        {
            // Validation has already checked the child's definition and
            // selected backend. Require this use to follow that same move.
            let scan = observed.get_mut("prefix").context("missing iterator scan")?;
            ensure!(scan.scanner.as_ref() == Some(&new), "changed projected iterator scan");
            scan.scanner = Some(old.clone());
        }
        ensure!(observed == self.evidence, "changed iterator fields, readers or scanner");
        Ok(())
    }
}
