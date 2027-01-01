//! Recover the dependency closure of a calculated integer member.
//! In particular, a second trait can forward an answer from the first.
use super::*;
use syn::{Expr, ImplItemConst, TraitItemConst, spanned::Spanned, visit::Visit};

type Site = (PathBuf, usize);

#[derive(Debug, PartialEq, Eq, Default)]
struct Facts {
    fields: BTreeMap<String, (Member, Site)>,
    definitions: BTreeMap<Site, (String, bool)>,
    uses: BTreeMap<Site, Read>,
}

#[derive(Debug, PartialEq, Eq)]
struct Read {
    end: usize,
    field: String,
    ty: String,
    owner: String,
    usage: String,
}

fn primitive(name: &str) -> bool {
    matches!(name, "u8" | "u16" | "u32" | "u64" | "u128" | "usize" | "i8" | "i16" | "i32" | "i64" | "i128" | "isize")
}

fn facts(src: &Path, text: &str) -> Result<Facts> {
    let mut active = BTreeSet::new();
    let entries =
        text.lines().filter(|s| s.starts_with("value_")).map(|s| s.split('\t').collect::<Vec<_>>()).collect::<Vec<_>>();
    for row in &entries {
        if let ["value_def", key, _, "recursive", _] = row.as_slice() {
            active.insert(*key);
        }
    }
    loop {
        let n = active.len();
        for row in &entries {
            if let ["value_read", key, owner, "formula" | "self", ..] = row.as_slice()
                && active.contains(*key)
            {
                active.insert(*owner);
            }
        }
        if active.len() == n {
            break;
        }
    }
    let mut result = Facts::default();
    for row in entries {
        match row.as_slice() {
            ["value_decl", field, owner, name, place, ty, status] if active.contains(*field) => {
                ensure!(
                    *status == "required"
                        && field.strip_prefix(*owner).is_some_and(|s| s.strip_prefix("::") == Some(*name)),
                    "unresolved integer declaration {field}"
                );
                syn::parse_str::<syn::Ident>(name)?;
                let method = format!("__bald_integer_{}", &digest_bytes(field.as_bytes())[..16]);
                let value = Member {
                    owner: owner.to_string(),
                    name: name.to_string(),
                    method,
                    ty: ty.to_string(),
                    carrier: None,
                };
                ensure!(
                    result.fields.insert(field.to_string(), (value, at(src, place)?)).is_none(),
                    "duplicate integer field {field}"
                );
            }
            ["value_def", field, place, role, ty] if active.contains(*field) => {
                ensure!(
                    primitive(ty) && matches!(*role, "recursive" | "plain"),
                    "unsupported integer calculation for {field}"
                );
                ensure!(
                    result.definitions.insert(at(src, place)?, (field.to_string(), false)).is_none(),
                    "ambiguous integer definition"
                );
            }
            ["value_read", key, owner, usage, start, end, ty] if active.contains(*key) || active.contains(*owner) => {
                let site = at(src, start)?;
                let (path, end) = at(src, end)?;
                ensure!(path == site.0 && site.1 < end && primitive(ty), "unexpected integer value read");
                let value = Read {
                    end,
                    field: key.to_string(),
                    ty: ty.to_string(),
                    owner: owner.to_string(),
                    usage: usage.to_string(),
                };
                ensure!(result.uses.insert(site, value).is_none(), "ambiguous integer value read");
            }
            _ => {}
        }
    }
    for (field, (_, site)) in &result.fields {
        ensure!(result.definitions.values().any(|(v, _)| v == field), "integer field has no checked implementation");
        ensure!(result.definitions.insert(site.clone(), (field.clone(), true)).is_none(), "ambiguous integer owner");
    }
    ensure!(active.len() == result.fields.len(), "incomplete calculated integer family");
    // Edges to proper type arguments decrease the structural size. An
    // edge on Self must not form a cycle at a fixed type.
    let mut pending = active;
    while !pending.is_empty() {
        let blocked = result
            .uses
            .values()
            .filter(|r| r.usage == "self" && pending.contains(r.field.as_str()))
            .map(|r| r.owner.as_str())
            .collect::<BTreeSet<_>>();
        let old = pending.len();
        pending.retain(|k| blocked.contains(k));
        ensure!(pending.len() < old, "cyclic integer calculation on Self");
    }
    Ok(result)
}

#[derive(Default)]
struct Syntax<'a> {
    decls: BTreeMap<usize, &'a TraitItemConst>,
    defs: BTreeMap<usize, &'a ImplItemConst>,
}
impl<'a> Visit<'a> for Syntax<'a> {
    fn visit_trait_item_const(&mut self, c: &'a TraitItemConst) {
        self.decls.insert(c.ident.span().byte_range().start, c);
    }
    fn visit_impl_item_const(&mut self, c: &'a ImplItemConst) {
        self.defs.insert(c.ident.span().byte_range().start, c);
    }
}

fn ident_path(input: &str, name: &str, method: &str) -> Result<String> {
    let expr = syn::parse_str::<syn::ExprPath>(input)?;
    let last = expr.path.segments.last().context("empty integer reference")?;
    ensure!(
        last.ident == name && last.arguments.is_empty() && expr.attrs.is_empty(),
        "expected an integer constant path"
    );
    let base = input.strip_suffix(name).context("missing integer member")?;
    ensure!(base.trim_end().ends_with("::"), "unqualified integer constant");
    Ok(format!("{base}{method}()"))
}

struct Formula<'a> {
    path: &'a Path,
    source: &'a str,
    owner: &'a str,
    facts: &'a Facts,
    seen: &'a mut BTreeSet<Site>,
}

impl Formula<'_> {
    fn render(&mut self, e: &Expr) -> Result<String> {
        let span = e.span().byte_range();
        let raw = self.source.get(span.clone()).context("invalid integer span")?;
        ensure!(
            !raw.contains('\n') && !raw.contains("/*") && !raw.contains("//"),
            "expected a direct single-line integer calculation"
        );
        Ok(match e {
            Expr::Lit(i) if i.attrs.is_empty() && matches!(i.lit, syn::Lit::Int(_)) => raw.into(),
            Expr::Path(_) => {
                let site = (self.path.to_owned(), span.start);
                let r = self.facts.uses.get(&site).context("missing resolved integer operand")?;
                ensure!(
                    r.owner == self.owner
                        && matches!(r.usage.as_str(), "formula" | "self")
                        && r.end == span.end
                        && self.seen.insert(site),
                    "integer expression changed"
                );
                match self.facts.fields.get(&r.field) {
                    Some((m, _)) => ident_path(raw, &m.name, &m.method)?,
                    None => raw.into(),
                }
            }
            Expr::Paren(v) if v.attrs.is_empty() => format!("({})", self.render(&v.expr)?),
            Expr::Cast(c) if c.attrs.is_empty() => {
                let ty = &self.source[c.ty.span().byte_range()];
                ensure!(primitive(ty), "expected a primitive integer cast");
                format!("({} as {ty})", self.render(&c.expr)?)
            }
            Expr::Unary(u) if u.attrs.is_empty() => {
                let arg = self.render(&u.expr)?;
                match u.op {
                    syn::UnOp::Neg(_) => format!("({arg}).checked_neg().unwrap()"),
                    syn::UnOp::Not(_) => format!("(!({arg}))"),
                    _ => bail!("unexpected unary operation in integer calculation"),
                }
            }
            Expr::Binary(b) if b.attrs.is_empty() => {
                let a = self.render(&b.left)?;
                let z = self.render(&b.right)?;
                let op = &self.source[b.op.span().byte_range()];
                match op {
                    "&" | "^" | "|" => format!("(({a}) {op} ({z}))"),
                    "<<" | ">>" => {
                        let shift = syn::parse_str::<syn::LitInt>(&z)?;
                        ensure!(shift.base10_parse::<u32>()? < 8, "unbounded shift in integer calculation");
                        format!("(({a}) {op} {z})")
                    }
                    // A constant fails on overflow even in a release build.
                    // Never turn this into a wrapping arithmetic operation.
                    "+" | "-" | "*" => {
                        let operation = match op {
                            "+" => "checked_add",
                            "-" => "checked_sub",
                            _ => "checked_mul",
                        };
                        format!("({a}).{operation}({z}).unwrap()")
                    }
                    _ => bail!("unsupported binary operation in integer calculation"),
                }
            }
            _ => bail!("unsupported integer expression"),
        })
    }
}

fn allowed(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().all(|a| a.path().is_ident("doc") || a.path().is_ident("cfg") || a.path().is_ident("allow"))
}

fn edit_declarations(src: &Path, facts: &Facts, changes: &mut Edits) -> Result<BTreeSet<Site>> {
    let mut seen = BTreeSet::new();
    for path in facts.definitions.keys().map(|(p, _)| p).collect::<BTreeSet<_>>() {
        let text = fs::read_to_string(path)?;
        let parsed = syn::parse_file(&text)?;
        let mut syntax = Syntax::default();
        syntax.visit_file(&parsed);
        for ((file, pos), (field, decl)) in facts.definitions.iter().filter(|((p, _), _)| p == path) {
            let m = &facts.fields[field].0;
            let (start, end, signature, value) = if *decl {
                let d = syntax.decls.get(pos).context("integer field is not a direct trait item")?;
                ensure!(
                    d.ident == m.name
                        && d.default.is_none()
                        && d.generics.params.is_empty()
                        && d.generics.where_clause.is_none()
                        && allowed(&d.attrs),
                    "expected a required integer member"
                );
                (d.const_token.span().byte_range().start, d.semi_token.span().byte_range().end, &d.ty, None)
            } else {
                let d = syntax.defs.get(pos).context("integer definition is not a direct impl item")?;
                ensure!(
                    d.ident == m.name
                        && d.defaultness.is_none()
                        && d.generics.params.is_empty()
                        && d.generics.where_clause.is_none()
                        && allowed(&d.attrs),
                    "expected a fixed integer implementation"
                );
                let rendered = Formula { path, source: &text, owner: field, facts, seen: &mut seen }.render(&d.expr)?;
                // Parenthesize operands, but leave the return expression
                // itself bare even in a crate that denies unused_parens.
                let mut body = syn::parse_str::<Expr>(&rendered)?;
                while let Expr::Paren(p) = body {
                    body = *p.expr;
                }
                let rendered = rendered[body.span().byte_range()].to_owned();
                (d.const_token.span().byte_range().start, d.semi_token.span().byte_range().end, &d.ty, Some(rendered))
            };
            let ty = &text[signature.span().byte_range()];
            syn::parse_str::<syn::Ident>(ty)?;
            ensure!(*decl || primitive(ty), "expected a primitive integer return");
            let original = &text[start..end];
            ensure!(
                !original.contains('\n') && !original.contains("/*") && !original.contains("//"),
                "unexpected tokens in calculated integer item"
            );
            let new = match value {
                None => format!("#[doc(hidden)] fn {}() -> {ty};", m.method),
                Some(v) => format!("#[inline(always)] fn {}() -> {ty} {{ {v} }}", m.method),
            };
            changes.push(src, file, start..end, new, field, if *decl { "declaration" } else { "calculation" })?;
        }
    }
    Ok(seen)
}

// Only the original library's tail reads and test-only expressions can
// become calls. Other crates must supply compile-time values.
pub(super) fn plan(src: &Path, lib: &str, tests: &str, edits: &mut Edits) -> Result<Fields> {
    let before = facts(src, lib)?;
    let both = facts(src, tests)?;
    ensure!(
        before.fields == both.fields && before.definitions == both.definitions,
        "calculated integer definitions changed in tests"
    );
    for (site, read) in &before.uses {
        ensure!(both.uses.get(site) == Some(read), "integer read changed in tests");
        ensure!(
            matches!(read.usage.as_str(), "formula" | "self" | "tail"),
            "expected an integer formula or direct tail read"
        );
    }
    let mut seen = edit_declarations(src, &before, edits)?;
    for (site, read) in &both.uses {
        let (path, start) = site;
        let in_lib = before.uses.contains_key(site);
        if matches!(read.usage.as_str(), "formula" | "self") {
            ensure!(seen.remove(site), "unmatched integer calculation input");
            continue;
        }
        let (m, _) = before.fields.get(&read.field).context("unresolved integer read")?;
        ensure!(read.owner == "-" && (!in_lib || read.usage == "tail"), "unexpected integer reader");
        let input = fs::read_to_string(path)?;
        let name = ident_path(input.get(*start..read.end).context("integer path out of bounds")?, &m.name, &m.method)?;
        edits.push(src, path, *start..read.end, name, &read.field, if in_lib { "tail read" } else { "test read" })?;
    }
    ensure!(seen.is_empty(), "missing integer input in test mode");
    Ok(before.fields.into_iter().map(|(field, (v, _))| (field, v)).collect())
}
