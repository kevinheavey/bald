//! Rattle passes str and slice operands to equality by reference. A bare
//! implementation and an independent borrowed one cannot silently become
//! the same operation. Only merge checked pairs and materialize the reference
//! comparisons Rust would have obtained from core's blanket impls.
use crate::{graph::Package, resolve::Resolver};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    ops::Range,
    path::{Path, PathBuf},
};
use syn::{Expr, ItemImpl, Type, spanned::Spanned, visit::Visit};

#[derive(Default, PartialEq, Eq)]
struct Pair {
    bare: Option<String>,
    borrowed: Option<String>,
    uses: Vec<(String, String)>,
    explicit: bool,
    delegates: BTreeMap<String, (String, String)>,
}
type Key<'a> = (&'a str, &'a str, &'a str);
fn inventory(input: &str) -> Result<BTreeMap<Key<'_>, Pair>> {
    let mut result = BTreeMap::<_, Pair>::new();
    for s in input.lines().filter(|s| s.starts_with("eq_")) {
        let fields = s.split('\t').collect::<Vec<_>>();
        let [kind, side, width, local, tail @ ..] = fields.as_slice() else { bail!("invalid comparison record") };
        let pair = result.entry((*side, *width, *local)).or_default();
        match (*kind, tail) {
            ("eq_impl", [mode, start]) => {
                let slot = match *mode {
                    "bare" => &mut pair.bare,
                    "borrowed" => &mut pair.borrowed,
                    _ => bail!("unexpected comparison operand"),
                };
                ensure!(slot.replace((*start).into()).is_none(), "multiple implementations for one comparison");
            }
            ("eq_operand", [lo, hi]) => pair.uses.push(((*lo).into(), (*hi).into())),
            ("eq_explicit", [_]) => pair.explicit = true,
            ("eq_delegate", [mode, target, site]) => {
                ensure!(
                    matches!(*mode, "bare" | "borrowed")
                        && !target.is_empty()
                        && !site.is_empty()
                        && pair.delegates.insert((*mode).into(), ((*target).into(), (*site).into())).is_none(),
                    "invalid equality delegate"
                );
            }
            _ => bail!("invalid comparison record"),
        }
    }
    Ok(result)
}

fn pairs(input: &str) -> Result<BTreeMap<Key<'_>, Pair>> {
    let mut result = inventory(input)?;
    result.retain(|_, pair| pair.bare.is_some());
    Ok(result)
}

fn pos(position: &str, base: &Path) -> Result<(PathBuf, usize)> {
    let (path, offset) = position.rsplit_once(':').context("comparison inside an expansion")?;
    let path = Path::new(path);
    ensure!(path.canonicalize()?.starts_with(base.canonicalize()?), "comparison outside source root");
    Ok((path.strip_prefix(base)?.into(), offset.parse()?))
}

fn plain(ty: &Type) -> Option<&syn::Ident> {
    let Type::Path(ty) = ty else { return None };
    ty.qself.is_none().then(|| ty.path.get_ident()).flatten()
}
fn shared(ty: &Type) -> Option<&Type> {
    let Type::Reference(r) = ty else { return None };
    (r.mutability.is_none() && r.lifetime.is_none()).then_some(&r.elem)
}
fn view(ty: &Type, width: &str) -> bool {
    match width {
        "str" => plain(ty).is_some_and(|s| s == "str"),
        "bytes" => matches!(ty,Type::Slice(s) if plain(&s.elem).is_some_and(|i|i=="u8")),
        _ => false,
    }
}
fn named(e: &Expr, name: &str) -> bool {
    matches!(e,Expr::Path(p) if p.qself.is_none() && p.attrs.is_empty() && p.path.is_ident(name))
}
fn deref(e: &Expr) -> Option<&Expr> {
    let Expr::Unary(x) = e else { return None };
    (x.attrs.is_empty() && matches!(x.op, syn::UnOp::Deref(_))).then_some(&x.expr)
}
fn derefs(e: &Expr, name: &str, n: usize) -> bool {
    if n == 0 { named(e, name) } else { deref(e).is_some_and(|d| derefs(d, name, n - 1)) }
}
fn comparison(e: &Expr) -> Option<(&Expr, &Expr)> {
    let Expr::Binary(binary) = e else { return None };
    (binary.attrs.is_empty() && matches!(binary.op, syn::BinOp::Eq(_))).then_some((&binary.left, &binary.right))
}

struct Method<'a> {
    range: Range<usize>,
    item: &'a ItemImpl,
    local: &'a syn::Ident,
    argument: &'a syn::Ident,
    parameter: &'a Type,
    expression: &'a Expr,
    inline: bool,
}

fn method<'a>(item: &'a ItemImpl, width: &str, reverse: bool, borrowed: bool) -> Option<Method<'a>> {
    let (None, trait_path, _) = item.trait_.as_ref()? else { return None };
    let s = trait_path.segments.last()?;
    let syn::PathArguments::AngleBracketed(args) = &s.arguments else { return None };
    let syn::GenericArgument::Type(rhs) = args.args.first()? else { return None };
    if s.ident != "PartialEq"
        || args.args.len() != 1
        || !item.attrs.is_empty()
        || item.unsafety.is_some()
        || item.defaultness.is_some()
        || !item.generics.params.is_empty()
        || item.generics.where_clause.is_some()
    {
        return None;
    }
    let (local, wide) = if reverse { (plain(rhs)?, item.self_ty.as_ref()) } else { (plain(&item.self_ty)?, rhs) };
    if !view(if borrowed { shared(wide)? } else { wide }, width) {
        return None;
    }
    let [syn::ImplItem::Fn(f)] = item.items.as_slice() else { return None };
    let inline = match f.attrs.as_slice() {
        [] => false,
        [a] if matches!(&a.meta,syn::Meta::Path(p) if p.is_ident("inline")) => true,
        _ => return None,
    };
    let mut inputs = f.sig.inputs.iter();
    let syn::FnArg::Receiver(receiver) = inputs.next()? else { return None };
    let syn::FnArg::Typed(parameter) = inputs.next()? else { return None };
    let syn::Pat::Ident(arg) = parameter.pat.as_ref() else { return None };
    let [syn::Stmt::Expr(expr, None)] = f.block.stmts.as_slice() else { return None };
    if inputs.next().is_some()
        || f.sig.ident != "eq"
        || !f.sig.generics.params.is_empty()
        || f.sig.generics.where_clause.is_some()
        || !receiver.attrs.is_empty()
        || receiver.reference.is_none()
        || receiver.mutability.is_some()
        || receiver.colon_token.is_some()
        || !parameter.attrs.is_empty()
        || !arg.attrs.is_empty()
        || arg.mutability.is_some()
        || arg.by_ref.is_some()
        || arg.subpat.is_some()
    {
        return None;
    }
    let target = shared(&parameter.ty)?;
    if reverse {
        if plain(target)? != local {
            return None;
        }
    } else if !view(if borrowed { shared(target)? } else { target }, width) {
        return None;
    }
    Some(Method {
        range: item.span().byte_range(),
        item,
        local,
        argument: &arg.ident,
        parameter: &parameter.ty,
        expression: expr,
        inline,
    })
}

// The borrowed form either forwards to the bare one via Rust's reference
// blanket impl, or repeats exactly the same field comparison with one more
// dereference. Do not equate two bodies by printing or comparing tokens.
fn agrees(a: &Method<'_>, b: &Method<'_>, reverse: bool) -> bool {
    if a.local != b.local || a.inline != b.inline {
        return false;
    }
    let Some((l, r)) = comparison(b.expression) else { return false };
    let arg = &b.argument.to_string();
    if !reverse && ((named(l, "self") && derefs(r, arg, 1)) || (derefs(l, "self", 1) && derefs(r, arg, 2))) {
        return true;
    }
    let Some((x, y)) = comparison(a.expression) else { return false };
    if reverse {
        return derefs(l, arg, 1)
            && derefs(r, "self", 2)
            && derefs(x, &a.argument.to_string(), 1)
            && derefs(y, "self", 1);
    }
    let (Expr::Field(f), Expr::Field(g)) = (x, l) else { return false };
    let same = match (&f.member, &g.member) {
        (syn::Member::Named(n), syn::Member::Named(m)) => n == m,
        (syn::Member::Unnamed(n), syn::Member::Unnamed(m)) => n.index == m.index,
        _ => false,
    };
    same && f.attrs.is_empty()
        && g.attrs.is_empty()
        && named(&f.base, "self")
        && named(&g.base, "self")
        && named(y, &a.argument.to_string())
        && derefs(r, arg, 1)
}

// The borrowed operand may also be consumed via str::as_bytes(). Require
// exactly one resolved method at each source site in each configuration.
// Comparing spelling alone would miss an extension trait on &str.
fn matching_views(bare: &Method<'_>, borrowed: &Method<'_>, path: &Path, evidence: [&str; 2]) -> bool {
    fn view_at(e: &Expr, receiver: &str, path: &Path) -> Option<String> {
        let Expr::MethodCall(call) = e else { return None };
        (call.attrs.is_empty()
            && call.method == "as_bytes"
            && call.turbofish.is_none()
            && call.args.is_empty()
            && named(&call.receiver, receiver))
        .then(|| format!("byte_view\t{}:{}\t", path.display(), call.method.span().byte_range().start))
    }
    let check = |a: &Expr, b: &Expr, x: &str, y: &str, owner: &str| {
        let (Some(left), Some(right)) = (view_at(a, x, path), view_at(b, y, path)) else { return false };
        evidence.iter().all(|records| {
            let mut l = records.lines().filter_map(|line| line.strip_prefix(&left));
            let mut r = records.lines().filter_map(|line| line.strip_prefix(&right));
            matches!((l.next(), r.next()), (Some(f), Some(g)) if f == g && f.split_once('\t').is_some_and(|(kind, _)| kind == owner))
                && l.next().is_none()
                && r.next().is_none()
        })
    };
    if bare.local != borrowed.local || bare.inline != borrowed.inline {
        return false;
    }
    let (Some((a, b)), Some((x, y))) = (comparison(bare.expression), comparison(borrowed.expression)) else {
        return false;
    };
    let left = &bare.argument.to_string();
    let right = &borrowed.argument.to_string();
    if derefs(a, "self", 2) && derefs(x, "self", 2) {
        return matches!((deref(b), deref(y)), (Some(u), Some(v)) if check(u, v, left, right, "str"));
    }
    check(a, x, "self", "self", "local") && check(b, y, left, right, "str")
}

// Materialize core's reference comparisons, including mutable references
// where Rattle can represent them. Always share the pointed-to value.
fn bridges(local: &syn::Ident, wide: &str, reverse: bool) -> String {
    let mut s = String::new();
    for owner in ["&", "&mut "] {
        for view in ["&", "&mut "] {
            if wide == "str" && view == "&mut " {
                continue;
            }
            let a = format!("{owner}{local}");
            let b = format!("{view}{wide}");
            let (l, r, call) = if reverse {
                (b, a, format!("<&{wide} as ::core::cmp::PartialEq<{local}>>::eq(&&**self, &**other)"))
            } else {
                (a, b, format!("<{local} as ::core::cmp::PartialEq<&{wide}>>::eq(&**self, &&**other)"))
            };
            s.push_str(&format!(
                r#"
impl ::core::cmp::PartialEq<{r}> for {l} {{
    #[inline]
    fn eq(&self, other: &{r}) -> bool {{
        {call}
    }}
}}
"#
            ));
        }
    }
    s
}

#[derive(Default, PartialEq, Eq)]
struct Syntax {
    comparisons: BTreeSet<(usize, usize)>,
    opaque: bool,
}
impl<'a> Visit<'a> for Syntax {
    fn visit_expr_binary(&mut self, binary: &'a syn::ExprBinary) {
        if matches!(binary.op, syn::BinOp::Eq(_) | syn::BinOp::Ne(_)) {
            for operand in [&binary.left, &binary.right] {
                let r = operand.span().byte_range();
                self.comparisons.insert((r.start, r.end));
            }
        }
        syn::visit::visit_expr_binary(self, binary);
    }
    fn visit_macro(&mut self, _: &'a syn::Macro) {
        self.opaque = true;
    }
    fn visit_item(&mut self, _: &'a syn::Item) {
        self.opaque = true;
    }
    fn visit_attribute(&mut self, _: &'a syn::Attribute) {
        self.opaque = true;
    }
}

#[derive(Default, PartialEq, Eq)]
struct Edits {
    changes: Vec<(Range<usize>, String)>,
    operands: Vec<Range<usize>>,
}

fn rewrite(src: &Path, file: &Path, mut edits: Edits) -> Result<usize> {
    let path = src.join(file);
    let mut text = fs::read_to_string(&path)?;
    let mut count = 0;
    if !edits.operands.is_empty() {
        let mut syntax = Syntax::default();
        for item in &syn::parse_file(&text)?.items {
            syn::visit::visit_item(&mut syntax, item);
        }
        for r in edits.operands {
            if edits.changes.iter().any(|(change, _)| change.contains(&r.start) && change.end >= r.end) {
                continue;
            }
            ensure!(
                syntax.comparisons.contains(&(r.start, r.end)),
                "unsized comparison in opaque macro or unsupported syntax"
            );
            let expr = text.get(r.clone()).context("invalid operand span")?;
            edits.changes.push((r, format!("&({expr})")));
            count += 1;
        }
    }
    edits.changes.sort_by_key(|(r, _)| r.start);
    let mut limit = text.len();
    for (r, replacement) in edits.changes.into_iter().rev() {
        ensure!(r.end <= limit && text.get(r.clone()).is_some(), "overlapping comparison rewrites");
        limit = r.start;
        text.replace_range(r, &replacement);
    }
    fs::write(path, text)?;
    Ok(count)
}

pub fn apply(
    src: &Path,
    input: &Path,
    id: &str,
    p: &Package,
    resolver: &Resolver<'_>,
    records: &str,
    notes: &mut Vec<String>,
) -> Result<Vec<Value>> {
    let active = pairs(records)?;
    if active.is_empty() {
        return Ok(vec![]);
    }
    // No source impl is editable when the whole set came from expansions.
    // Preserve the complete impls and their callers as inputs to Rattle. In
    // particular, do not require unrelated dev-dependencies merely to decide
    // that there is nothing this pass can change. Mixed pairs still fail.
    if active.values().all(|pair| {
        pair.bare.as_deref() == Some("expanded") && pair.borrowed.as_deref().is_none_or(|site| site == "expanded")
    }) {
        notes.push(format!(
            "left {} macro-generated unsized PartialEq implementations and all their uses unchanged. Rattle support is unconfirmed",
            active.len()
        ));
        return Ok(vec![]);
    }
    ensure!(
        active
            .values()
            .all(|pair| pair.bare.as_deref() != Some("expanded") && pair.borrowed.as_deref() != Some("expanded")),
        "unsized equality mixes macro-generated and editable implementations"
    );
    let alt = resolver
        .inspect_mode(id, p, input, !p.test)
        .context("checking unsized equality in the alternate configuration")?;
    ensure!(active == pairs(&alt)?, "unsized comparisons differ in test mode");
    let mut changes = vec![];
    let mut edits = BTreeMap::<PathBuf, Edits>::new();
    let mut required = BTreeSet::new();
    for ((side, width, ty), pair) in active {
        ensure!(!pair.explicit, "explicit call to an unsized equality method at {ty}");
        let reverse = side == "lhs";
        let wide = if width == "str" { "str" } else { "[u8]" };
        let (file, first) = pos(pair.bare.as_deref().unwrap(), input)?;
        let second = pair.borrowed.as_deref().map(|site| pos(site, input)).transpose()?;
        ensure!(!reverse || second.is_some(), "unpaired reverse {wide} equality at {ty}");
        ensure!(second.as_ref().is_none_or(|(other, _)| other == &file), "equality pair in different modules");
        let second = second.map(|(_, start)| start);
        let text = fs::read_to_string(src.join(&file))?;
        let tree = syn::parse_file(&text)?;
        let find = |at, borrowed| -> Result<_> {
            let found = tree
                .items
                .iter()
                .find_map(|item| {
                    if let syn::Item::Impl(i) = item
                        && i.impl_token.span.byte_range().start == at
                    {
                        method(i, width, reverse, borrowed)
                    } else {
                        None
                    }
                })
                .with_context(|| {
                    let kind = if second.is_some() { "comparison" } else { "unpaired comparison" };
                    format!("unsupported {kind} header at {}:{at}", file.display())
                })?;
            let mut syntax = Syntax::default();
            syntax.visit_expr(found.expression);
            ensure!(!syntax.opaque, "opaque equality body at {}:{at}", file.display());
            Ok(found)
        };
        let bare = find(first, false)?;
        let borrowed = second.map(|at| find(at, true)).transpose()?;
        let delegate = borrowed.as_ref().and_then(|b| {
            let same = bare.local == b.local && bare.inline == b.inline;
            let target = pair.delegates.get("bare")?;
            (same && pair.delegates.get("borrowed") == Some(target)).then_some(&target.0)
        });
        if let Some(target) = delegate {
            required.insert((side.to_owned(), width.to_owned(), target.clone()));
        }
        if let Some(existing) = &borrowed {
            ensure!(
                delegate.is_some()
                    || agrees(&bare, existing, reverse)
                    || (!reverse
                        && width == "str"
                        && matching_views(&bare, existing, &input.join(&file), [records, &alt])),
                "cannot merge distinct {wide} equality implementations for {}",
                bare.local
            );
        }
        let fields = edits.entry(file.clone()).or_default();
        let removed = if reverse {
            bare.range.clone()
        } else {
            // Preserve the original Self and argument type inside the
            // canonical implementation. Destructure just the new reference.
            let trait_path = &bare.item.trait_.as_ref().unwrap().1;
            let syn::PathArguments::AngleBracketed(args) = &trait_path.segments.last().unwrap().arguments else {
                unreachable!()
            };
            for span in [args.args.first().unwrap().span(), bare.argument.span(), bare.parameter.span()] {
                let at = span.byte_range().start;
                fields.changes.push((at..at, "&".into()));
            }
            // An unpaired RHS has no competing implementation. Keep its
            // body intact and put reference bridges after the impl.
            borrowed.map_or(bare.range.end..bare.range.end, |existing| existing.range)
        };
        fields.changes.push((removed, bridges(bare.local, wide, reverse)));
        let reason = if second.is_some() {
            "Rust blanket comparisons and a checked pair share one borrowed implementation"
        } else {
            "retain the sole comparison body and adapt its operand and Rust reference comparisons"
        };
        changes.push(json!({"kind":"borrowed-equality","classification":"experimental","rule":"borrowed equality",
            "limit":"Changing the comparison operand to a shared reference can affect downstream trait bounds. Clients require their own checks.","file":file,"bare":first,"borrowed":second,
            "type":bare.local.to_string(),"side":side,"operand":wide,"reason":reason,"delegate":delegate}));
        for (lo, hi) in pair.uses {
            let (file, start) = pos(&lo, input)?;
            let (other, end) = pos(&hi, input)?;
            ensure!(file == other && start < end, "mismatched equality operand span");
            edits.entry(file).or_default().operands.push(start..end);
        }
    }
    for (file, ops) in edits {
        let count = rewrite(src, &file, ops)?;
        if count > 0 {
            changes.push(json!({"kind":"borrowed-operands","file":file,"count":count}));
        }
    }
    for test in [false, true] {
        let checked = resolver.inspect_mode(id, p, src, test)?;
        let after = inventory(&checked)?;
        ensure!(after.values().all(|pair| pair.bare.is_none()), "unresolved unsized comparisons");
        let seen = after
            .into_iter()
            .filter_map(|((side, width, _), p)| {
                let (target, _) = p.delegates.get("borrowed")?;
                p.borrowed.as_ref()?;
                Some((side.to_owned(), width.to_owned(), target.clone()))
            })
            .collect::<BTreeSet<_>>();
        ensure!(required.is_subset(&seen), "borrowed comparison delegate or argument order changed");
    }
    Ok(changes)
}

#[cfg(test)]
mod delegates;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::Graph;
    use std::process::Command;

    const VIEWS: &str = r#"
pub struct Tag(Vec<u8>);
impl Tag { fn as_bytes(&self) -> &[u8] { self.0.as_slice() } }
impl PartialEq<[u8]> for Tag {
    #[inline]
    fn eq(&self, rhs: &[u8]) -> bool { self.as_bytes() == rhs }
}
impl PartialEq<str> for Tag {
    fn eq(&self, rhs: &str) -> bool { self.as_bytes() == rhs.as_bytes() }
}
impl PartialEq<&str> for Tag {
    fn eq(&self, raw: &&str) -> bool { self.as_bytes() == raw.as_bytes() }
}
fn compare(tag: Tag, text: &str, bytes: &mut [u8]) {
    let a = tag == *bytes;
    let b = &tag == bytes;
    let c = tag == *text;
    let d = tag == text;
    let wrong = tag != *b"other".as_slice();
    assert!(a && b && c && d && wrong);
}
#[test] fn compare_views() {
    compare(Tag(vec![120, 0, 121]), "x\0y", &mut [120, 0, 121]);
}
"#;

    #[test]
    fn unpaired_operand_and_resolved_string_views() -> Result<()> {
        let graph = Graph::new();
        let resolver = Resolver::new(&graph)?;
        let root = tempfile::tempdir()?;
        let p = Package { src: root.path().to_path_buf(), edition: "2024".into(), test: true, ..Default::default() };
        let path = p.src.join("lib.rs");
        let adapt = |source: &str| {
            fs::write(&path, source)?;
            let records = resolver.inspect("views", &p, &p.src)?;
            apply(&p.src, &p.src, "views", &p, &resolver, &records, &mut vec![])
        };
        let changes = adapt(VIEWS)?;
        assert_eq!(changes.iter().filter(|e| e["kind"] == "borrowed-equality").count(), 2);
        assert_eq!(changes.iter().filter(|e| e["kind"] == "borrowed-equality" && e["borrowed"].is_null()).count(), 1);
        let generated = fs::read_to_string(&path)?;
        assert!(generated.contains("#[inline]"));
        assert!(generated.contains("self.as_bytes() == rhs }"));
        assert!(adapt(&generated)?.is_empty());
        let binary = root.path().join("run");
        for program in [VIEWS, &generated] {
            fs::write(&path, program)?;
            let result = Command::new("rustc")
                .args(["--edition=2024", "-O", "--test"])
                .arg(&path)
                .arg("-o")
                .arg(&binary)
                .output()?;
            ensure!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
            assert!(Command::new(&binary).status()?.success());
        }
        let deref = VIEWS
            .replace("self.as_bytes() == rhs.as_bytes()", "**self == *rhs.as_bytes()")
            .replace("self.as_bytes() == raw.as_bytes()", "**self == *raw.as_bytes()");
        let deref = format!(
            "{deref}\nimpl std::ops::Deref for Tag {{
            type Target = [u8]; fn deref(&self) -> &[u8] {{ self.as_bytes() }}
        }}"
        );
        assert!(!adapt(&deref)?.is_empty());
        // A method on &str wins resolution at the &&str call. The bytes
        // differ even though both sides literally say `as_bytes()`.
        let ext = "trait Trick { fn as_bytes(&self)->&[u8]; }
            impl Trick for &str { fn as_bytes(&self)->&[u8]{b\"different\"} }";
        for bad in [
            format!("{VIEWS} {ext}"),
            format!("{deref} {ext}"),
            format!("{VIEWS} #[cfg(test)] mod x {{ pub {ext} }} #[cfg(test)] use x::Trick;"),
            VIEWS.replace("self.as_bytes() == raw.as_bytes()", "raw.as_bytes() == self.as_bytes()"),
        ] {
            let error = adapt(&bad).unwrap_err();
            assert!(format!("{error:#}").contains("distinct"), "{error:#}");
        }
        let missing = "impl PartialEq<Tag> for [u8] { fn eq(&self, x:&Tag)->bool { self == x.as_bytes() } }";
        assert!(adapt(&format!("{VIEWS}{missing}")).unwrap_err().to_string().contains("unpaired reverse"));
        Ok(())
    }

    #[test]
    #[ignore = "requires a configured Rattle workspace"]
    fn rattle_compares_views() -> Result<()> {
        let graph = Graph::new();
        let resolver = Resolver::new(&graph)?;
        let input = tempfile::tempdir()?;
        fs::write(input.path().join("lib.rs"), VIEWS)?;
        let p = Package { src: input.path().to_path_buf(), edition: "2024".into(), test: true, ..Default::default() };
        let (workspace, _) = crate::staging::workspace()?;
        let (label, _) = crate::emit::generate(&workspace, "views", &p, &BTreeMap::new(), &resolver)?;
        assert!(
            Command::new("bazel")
                .current_dir(workspace)
                .args(["test", "--jobs=2", &format!("{label}:check")])
                .status()?
                .success()
        );
        Ok(())
    }

    #[test]
    fn macro_implementations_are_opaque_as_a_group() -> Result<()> {
        let graph = Graph::new();
        let resolver = Resolver::new(&graph)?;
        let project = tempfile::tempdir()?;
        let source = project.path().join("src");
        fs::create_dir(&source)?;
        let path = source.join("lib.rs");
        let package = Package { src: source.clone(), edition: "2024".into(), ..Default::default() };
        let bare = "impl PartialEq<str> for Tag { fn eq(&self, _: &str) -> bool { true } }";
        let borrowed = "impl PartialEq<&str> for Tag { fn eq(&self, _: &&str) -> bool { false } }";
        let input = format!(
            "pub struct Tag; macro_rules! make {{ () => {{ {bare} {borrowed} }} }} make!();
             pub fn query(tag:Tag, x:&str) -> (bool,bool) {{ (tag == *x, tag == x) }}
             #[cfg(test)] use external_dev_dependency::TestCase;"
        );
        let output = project.path().join("build");
        fs::create_dir(&output)?;
        fs::write(&path, &input)?;
        let mut notes = vec![];
        let (label, changes) = crate::emit::generate_with_contracts(
            &output,
            "wrapper",
            &package,
            &BTreeMap::new(),
            &resolver,
            None,
            &mut notes,
        )?;
        assert_eq!(notes.len(), 1);
        assert!(notes[0].contains("macro-generated unsized PartialEq"));
        assert!(changes.is_empty());
        let staged = output.join(label.trim_start_matches("//")).join("src/lib.rs");
        assert_eq!(fs::read_to_string(staged)?, input);
        // If even one side might be changed, never rewrite only half the set.
        let mixed = format!("pub struct Tag; macro_rules! make {{ () => {{ {bare} }} }} make!(); {borrowed}");
        fs::write(&path, &mixed)?;
        let err = crate::emit::generate(&output, "wrapper", &package, &BTreeMap::new(), &resolver).unwrap_err();
        assert!(format!("{err:#}").contains("mixes macro-generated"), "{err:#}");
        assert_eq!(fs::read_to_string(&path)?, mixed);
        Ok(())
    }

    const SRC: &str = r#"
pub struct Symbol(pub Vec<u8>);
impl PartialEq<str> for Symbol {
    fn eq(&self, word:&str)->bool { self.0 == word.as_bytes() }
}
impl PartialEq<&str> for Symbol {
    fn eq(&self, v:&&str)->bool { self == *v }
}
impl PartialEq<Symbol> for str {
    fn eq(&self, name:&Symbol)->bool { *name == *self }
}
impl PartialEq<Symbol> for &str {
    fn eq(&self, name:&Symbol)->bool { *name == **self }
}
impl PartialEq<[u8]> for Symbol {
    fn eq(&self, bytes:&[u8])->bool {self.0 == bytes}
}
impl PartialEq<&[u8]> for Symbol {
    fn eq(&self, other:&&[u8])->bool {self.0 == *other}
}
pub fn wide(a:&Symbol, s:&str, bytes:&[u8])->[bool;4]{
    [*a==*s,*s!=*a,*a==*bytes,a==s]
}
fn main() {
    for word in ["","abc","λ","a\0b"] {
        let mut a=Symbol(word.as_bytes().to_vec());
        for s in ["","abc","λ","a\0b"] {
            let mut bytes=s.as_bytes().to_vec();
            let ok=word==s;
            assert_eq!(wide(&a,s,&bytes),[ok,!ok,ok,ok]);
            assert_eq!(s==&a,ok);
            assert_eq!(s==&mut a,ok);
            assert_eq!(&mut a==s,ok);
            assert_eq!(&a==bytes.as_mut_slice(),ok);
            assert_eq!(&mut a==bytes.as_mut_slice(),ok);
        }
    }
}
"#;
    #[test]
    fn pairs_require_the_same_comparison() -> Result<()> {
        let graph = Graph::new();
        let resolver = Resolver::new(&graph)?;
        let root = tempfile::tempdir()?;
        let path = root.path().join("lib.rs");
        let p = Package { src: root.path().into(), edition: "2024".into(), ..Default::default() };
        let adapt = |source: &str| -> Result<_> {
            fs::write(&path, source)?;
            let records = resolver.inspect("test_eq", &p, &p.src)?;
            let changes = apply(&p.src, &p.src, "test_eq", &p, &resolver, &records, &mut vec![])?;
            Ok((fs::read_to_string(&path)?, changes))
        };
        let (translated, edits) = adapt(SRC)?;
        assert_eq!(edits.iter().filter(|e| e["kind"] == "borrowed-equality").count(), 3);
        assert_eq!(edits.iter().find(|e| e["kind"] == "borrowed-operands").unwrap()["count"], 4);
        assert_eq!(adapt(&translated)?, (translated.clone(), vec![]));
        for program in [SRC, &translated] {
            fs::write(&path, program)?;
            let exe = root.path().join("test");
            let result =
                Command::new("rustc").args(["--edition=2024", "-O"]).arg(&path).arg("-o").arg(&exe).output()?;
            ensure!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
            assert!(Command::new(exe).status()?.success());
        }
        for (bad, reason) in [
            (SRC.replace("self == *v", "false"), "distinct"),
            (SRC.replace("self.0 == *other", "self.0 != *other"), "distinct"),
            (SRC.replace("*name == **self", "true"), "distinct"),
            (SRC.replace("self == *v", "{ println!(\"side effect\"); self == *v }"), "opaque"),
            (SRC.replace("self == *v }", "self == *v } fn ne(&self,_:&&str)->bool{false}"), "header"),
            (format!("{SRC} fn explicit(x:&Symbol,s:&str)->bool {{ x.eq(s) }}"), "explicit"),
            (
                format!("{SRC} fn explicit(x:&Symbol,s:&str)->bool {{ <Symbol as PartialEq<str>>::eq(x,s) }}"),
                "explicit",
            ),
            (format!("{SRC} #[cfg(test)] fn other(x:&Symbol,s:&str)->bool{{ *x==*s }}"), "differ in test mode"),
            (format!("{SRC} fn other(x:&Symbol,s:&str){{assert!(*x==*s);}}"), "opaque"),
        ] {
            let error = adapt(&bad).unwrap_err();
            assert!(error.to_string().contains(reason), "expected {reason}, got {error:#}");
        }
        let single = "struct S;impl PartialEq<str> for S{fn eq(&self,_:&str)->bool{true}}";
        assert!(adapt(single).unwrap_err().to_string().contains("unsupported unpaired comparison header"));
        let shadow = format!("trait PartialEq<T:?Sized>{{fn eq(&self,x:&T)->bool;}} {single}");
        assert_eq!(adapt(&shadow)?, (shadow, vec![]));
        Ok(())
    }
}
