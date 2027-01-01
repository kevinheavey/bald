//! A two-way comparison macro can be instantiated for a slice and for
//! its reference. Only coalesce identical delegations. Custom ne/lt,
//! helper calls, extra items or independent arms are outside this rule.
use super::{Changes, Family, File, Items, part, tokens};
use anyhow::{Context, Result, bail, ensure};
use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
    path::Path,
};
use syn::{Token, Type, parse::Parser, punctuated::Punctuated, spanned::Spanned};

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
        let write = if bare_view { f.view(true, "'_") } else { format!("&mut {}", part(text, rhs)) };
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
) -> Result<(usize, BTreeSet<String>)> {
    let mut seen = BTreeMap::new();
    let mut owners = BTreeMap::new();
    let mut count = 0;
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
    Ok((count, supported))
}
