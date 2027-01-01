//! A two-way comparison macro can be instantiated for a slice and for
//! its reference. Only coalesce identical delegations. Custom ne/lt,
//! helper calls, extra items or independent arms are outside this rule.
use super::{Changes, Family, File, Items, part, tokens};
use anyhow::{Context, Result, bail, ensure};
use proc_macro2::{Delimiter, Group, TokenStream, TokenTree};
use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
    path::Path,
};
use syn::{Expr, ImplItem, Stmt, Token, Type, parse::Parser, punctuated::Punctuated, spanned::Spanned};

// Rattle cannot instantiate the trait's Self and Rhs with bare [u8].
// Borrow both *slice references*. Core forwards comparisons of shared
// references to their referents without copying or evaluating either
// operand again. Require &[u8] before as well as after adjustments.
fn references(call: &syn::ExprCall, edits: &mut Changes) -> Result<()> {
    ensure!(call.args.len() == 2, "non-binary byte comparison");
    for arg in &call.args {
        let offset = arg.span().byte_range().start;
        edits.0.push((offset..offset, "&".into()));
    }
    Ok(())
}

pub(super) fn direct(item: &syn::ItemImpl, targets: &str, edits: &mut Changes) -> Result<()> {
    let [ImplItem::Fn(method)] = item.items.as_slice() else { return Ok(()) };
    let [Stmt::Expr(Expr::Call(call), None)] = method.block.stmts.as_slice() else { return Ok(()) };
    let Expr::Path(p) = &*call.func else { return Ok(()) };
    if p.qself.is_none()
        && p.path.segments.iter().all(|s| s.arguments.is_none())
        && matches!(
            targets.split(',').next(),
            Some("core::cmp::PartialEq::eq<[u8]>" | "core::cmp::PartialOrd::partial_cmp<[u8]>")
        )
    {
        references(call, edits)?;
    }
    Ok(())
}

fn blocks(tokens: TokenStream) -> impl Iterator<Item = Group> {
    tokens.into_iter().filter_map(|token| match token {
        TokenTree::Group(g) if g.delimiter() == Delimiter::Brace => Some(g),
        _ => None,
    })
}

// Keep the original arm for any unchecked use of the macro, including
// an invocation in another module. The private arm is a copy of its
// checked tokens with only the two calls and the Cow loans edited.
const MARKER: &str = "@__bald_bytes ";

fn specialize(text: &str, def: &syn::ItemMacro, cow: bool, outer: &mut Changes) -> Result<()> {
    let body = def.mac.tokens.clone();
    let Some(TokenTree::Group(args)) = body.clone().into_iter().next() else { bail!("missing comparison matcher") };
    let start = args.span_open().byte_range().start;
    let marker = args.span_open().byte_range().end;
    let end = def.mac.delimiter.span().close().byte_range().start;
    let mut edits = Changes::default();
    edits.0.push((marker..marker, MARKER.into()));
    let mut count = 0;
    for block in blocks(body).flat_map(|arm| blocks(arm.stream())).flat_map(|imp| blocks(imp.stream())) {
        let method: syn::Block = syn::parse2(TokenTree::Group(block).into())?;
        let [Stmt::Local(binding), Stmt::Expr(Expr::Call(call), None)] = method.stmts.as_slice() else {
            bail!("unexpected comparison body")
        };
        references(call, &mut edits)?;
        if cow {
            // Keep the intermediate reference alive through the comparison.
            // Preserve Deref and the original AsRef target, including for str.
            let init = binding.init.as_ref().context("missing comparison projection")?;
            let Expr::MethodCall(project) = &*init.expr else { bail!("missing comparison AsRef") };
            let pos = binding.span().byte_range().start;
            let loan = part(text, &*project.receiver);
            edits.0.push((pos..pos, format!("let __bald_loan = {loan}; ")));
            edits.set(&*project.receiver, "__bald_loan");
        }
        count += 1;
    }
    ensure!(count == 2, "expected two byte comparison methods");
    outer.0.push((start..start, edits.render(text, start..end)?));
    Ok(())
}

fn delegation(def: &syn::ItemMacro, order: bool, array: bool, cow: bool, access: &str) -> Result<()> {
    let (tr, method, out) =
        if order { ("PartialOrd", "partial_cmp", "Option<Ordering>") } else { ("PartialEq", "eq", "bool") };
    let params = if array { "'a, const N:usize" } else { "'a" };
    let project = |var: &str| if cow { format!("(&**{var})") } else { var.to_string() };
    let left = project("self");
    let right = project("other");
    let expected = format!(
        r#"
        ($lhs:ty, $rhs:ty) => {{
            impl<{params}> {tr}<$rhs> for $lhs {{
                #[inline]
                fn {method}(&self, other: &$rhs)->{out} {{
                    let other: &[u8]={right}.as_ref();
                    {tr}::{method}(self.{access}(),other)
                }}
            }}
            impl<{params}> {tr}<$lhs> for $rhs {{
                #[inline]
                fn {method}(&self, other: &$lhs)->{out} {{
                    let this: &[u8]={left}.as_ref();
                    {tr}::{method}(this,other.{access}())
                }}
            }}
        }};
    "#
    );
    ensure!(
        def.mac.path.is_ident("macro_rules") && def.mac.tokens.to_string() == tokens(&expected)?,
        "unsupported comparison delegation in {}",
        def.ident.as_ref().unwrap()
    );
    Ok(())
}

fn operand(f: &Family<'_>, text: &str, t: &Type) -> Result<String> {
    let s = part(text, t);
    let bare = if let Type::Reference(r) = t {
        ensure!(r.mutability.is_none(), "mutable comparison operand");
        &*r.elem
    } else {
        t
    };
    match bare {
        Type::Path(p) if p.path.is_ident(f.name) => Ok(f.view(false, "'_")),
        Type::Path(p) if p.path.is_ident("str") => Ok("&'a str".into()),
        Type::Slice(_) if tokens(part(text, bare))? == tokens("[u8]")? => Ok("&'a [u8]".into()),
        _ if tokens(s)? == tokens(&format!("Cow<'a,{}>", f.name))? => Ok(format!("{}<'a>", f.carrier("Cow"))),
        _ => Ok(s.into()),
    }
}

// A source impl for A and B also supplies comparisons of their
// references via core::cmp. Both traits accept two shared or two
// exclusive references. Only equality accepts mixed references. Keep
// the reference lifetimes independent, particularly for &mut &'a T.
fn pairs(f: &Family<'_>, text: &str, lhs: &Type, rhs: &Type, equality: bool) -> Result<Vec<(String, String)>> {
    let left = part(text, lhs);
    let a = operand(f, text, lhs)?;
    let b = operand(f, text, rhs)?;
    let bare_view = matches!(rhs, Type::Path(p) if p.path.is_ident(f.name));
    let bare = bare_view || matches!(rhs, Type::Slice(_)) || matches!(rhs, Type::Path(p) if p.path.is_ident("str"));
    if left != f.name && !(left == f.owner && bare) {
        return Ok(vec![(a, b)]);
    }
    let (shared, unique) =
        if left == f.owner { (format!("&{left}"), format!("&mut {left}")) } else { (a.clone(), f.view(true, "'_")) };
    let mut pairs = vec![];
    let (read, write) = if bare {
        let write = if bare_view {
            f.view(true, "'_")
        } else if matches!(rhs, Type::Path(p) if p.path.is_ident("str")) {
            format!("{}<'_>", f.carrier("Text"))
        } else {
            format!("&mut {}", part(text, rhs))
        };
        (b, write)
    } else {
        // The by-value pair still handles an explicit dereference in
        // the original comparison, such as *packet == array.
        pairs.push((a, b.clone()));
        // Use the macro lifetime for a borrowed array, so the pair
        // coalesces with an explicit &'a [u8; N] instantiation.
        let read = if matches!(rhs, Type::Reference(_)) { format!("&{b}") } else { format!("&'a {b}") };
        (read, format!("&mut {b}"))
    };
    pairs.push((shared.clone(), read.clone()));
    pairs.push((unique.clone(), write.clone()));
    if equality {
        pairs.push((unique, read));
        pairs.push((shared, write));
    }
    Ok(pairs)
}

pub(super) fn apply(
    f: &Family<'_>,
    text: &str,
    path: &Path,
    items: &Items<'_>,
    sites: &File,
    edits: &mut Changes,
    covered: &mut Vec<Range<usize>>,
) -> Result<(usize, BTreeSet<String>, bool)> {
    let mut seen = BTreeMap::new();
    let mut owners = BTreeMap::new();
    let mut specialized = BTreeSet::new();
    let mut count = 0;
    let mut text_loan = false;
    for (start, rows) in &sites.macros {
        let Some(item) = items.macros.get(start) else {
            ensure!(rows.iter().all(|row| !row.related), "non-local byte comparison expansion");
            continue;
        };
        let args = Punctuated::<Type, Token![,]>::parse_terminated.parse2(item.mac.tokens.clone())?;
        ensure!(args.len() == 2, "expected a binary comparison macro");
        let left = part(text, &args[0]);
        if left != f.owner && !rows.iter().any(|row| row.related) {
            continue;
        }
        let [first, reverse] = rows.as_slice() else { bail!("expected two comparison implementations") };
        let tr = &first.tr;
        ensure!(
            tr == &reverse.tr && matches!(tr.as_str(), "core::cmp::PartialEq" | "core::cmp::PartialOrd"),
            "unexpected comparison traits"
        );
        let operator = if tr == "core::cmp::PartialEq" { "eq" } else { "partial_cmp" };
        let prefix = format!("core::convert::AsRef::as_ref,{tr}::{operator}<[u8]>,");
        let subject = if left == f.owner { &f.owner } else { f.name };
        ensure!(
            first.targets == reverse.targets
                && first.targets.starts_with(&prefix)
                && first.targets.ends_with(&format!("::{subject}::{}", f.access)),
            "comparison must delegate through AsRef and the byte accessor"
        );
        let name = item.mac.path.get_ident().context("qualified comparison macro")?;
        let mut definitions = items.macros.values().filter(|d| d.ident.as_ref() == Some(name));
        let def = definitions.next().context("nonlocal comparison macro")?;
        ensure!(definitions.next().is_none(), "ambiguous comparison macro");
        let right = part(text, &args[1]);
        text_loan |= right == "str";
        let ident = def.ident.as_ref().unwrap();
        let site = format!("{}:{}", path.display(), ident.span().byte_range().start);
        for (expansion, a, b) in [(first, left, right), (reverse, right, left)] {
            let fields = expansion.signature.split('|').collect::<Vec<_>>();
            let [def, lhs, rhs] = fields.as_slice() else { bail!("unsupported byte comparison types") };
            ensure!(
                *def == site && tokens(lhs)? == tokens(a)? && tokens(rhs)? == tokens(b)?,
                "comparison expansion disagrees with macro declaration or operands"
            );
        }
        let cow = right.starts_with("Cow<");
        let array = matches!(&args[1], Type::Array(_))
            || matches!(&args[1],Type::Reference(r) if matches!(&*r.elem,Type::Array(_)));
        delegation(def, tr == "core::cmp::PartialOrd", array, cow, f.access)?;
        if specialized.insert(site.clone()) {
            specialize(text, def, cow, edits)?;
        }
        // Vector owners keep their nominal type. A direct call
        // with a bare RHS can use a borrowed RHS only if the same macro
        // provided both impls in both directions for this owner.
        if left == f.owner {
            let (base, borrowed) = match &args[1] {
                Type::Reference(r) => (&*r.elem, true),
                t => (t, false),
            };
            let target = tokens(part(text, base))?;
            if matches!(target.as_str(), "str" | "[u8]") {
                let owner = first
                    .targets
                    .strip_prefix(&prefix)
                    .and_then(|s| s.strip_suffix(&format!("::{}", f.access)))
                    .context("missing byte comparison owner")?;
                let key = format!("{owner}|{tr}|{target}");
                let (definition, present) = owners.entry(key).or_insert_with(|| (site.clone(), [false; 2]));
                ensure!(*definition == site, "different owner comparison macros");
                ensure!(!present[borrowed as usize], "duplicate owner comparison");
                present[borrowed as usize] = true;
            }
        }
        // Repeat the checked macro call with the same cfg and attributes.
        // The comparison bodies stay in the macro.
        let mut rendered = Vec::new();
        for (a, b) in pairs(f, text, &args[0], &args[1], tr == "core::cmp::PartialEq")? {
            let key = (tr, tokens(&a)?, tokens(&b)?);
            if let Some(previous) = seen.insert(key, name) {
                ensure!(previous == name, "different comparison implementations project to the same pair");
                continue;
            }
            let mut one = Changes::default();
            let marker = item.mac.delimiter.span().open().byte_range().end;
            one.0.push((marker..marker, MARKER.into()));
            if left != a {
                one.set(&args[0], a);
            }
            if right != b {
                one.set(&args[1], b);
            }
            rendered.push(one.render(text, item.span().byte_range())?);
        }
        edits.set(*item, rendered.join("\n"));
        covered.push(item.span().byte_range());
        count += 1;
    }
    let supported = owners.into_iter().filter_map(|(key, (_, pair))| (pair == [true; 2]).then_some(key)).collect();
    Ok((count, supported, text_loan))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn require_exact_slice_arguments_and_an_inferred_self_type() -> Result<()> {
        let source = "impl PartialEq for Data {
            fn eq(&self, other:&Self)->bool { PartialEq::eq(self.raw(), other.raw()) }
        }";
        let render = |s: &str, targets: &str| -> Result<String> {
            let item = syn::parse_str(s)?;
            let mut edits = Changes::default();
            direct(&item, targets, &mut edits)?;
            edits.render(s, 0..s.len())
        };
        let checked = "core::cmp::PartialEq::eq<[u8]>,Data::raw,Data::raw";
        assert!(render(source, checked)?.contains("PartialEq::eq(&self.raw(), &other.raw())"));
        for other in ["core::cmp::PartialEq::eq,Data::raw,Data::raw", "other::PartialEq::eq<[u8]>"] {
            assert_eq!(render(source, other)?, source);
        }
        let explicit = source.replace("PartialEq::eq", "<[u8] as PartialEq>::eq");
        assert_eq!(render(&explicit, checked)?, explicit);
        Ok(())
    }
}
