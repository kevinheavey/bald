//! A two-way comparison macro can be instantiated for a slice and for
//! its reference. Only coalesce identical delegations. Custom ne/lt,
//! helper calls, extra items or independent arms are outside this rule.
use super::{Changes, Family, File, Items, part, tokens};
use anyhow::{Context, Result, bail, ensure};
use std::{collections::BTreeMap, ops::Range, path::Path};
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

pub(super) fn apply(
    f: &Family<'_>,
    text: &str,
    path: &Path,
    items: &Items<'_>,
    sites: &File,
    edits: &mut Changes,
    covered: &mut Vec<Range<usize>>,
) -> Result<usize> {
    let mut seen = BTreeMap::new();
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
        // A bare unsized RHS supports comparisons of *two* references
        // through core's blanket impl for &A and &B. Once the RHS is a
        // value, keep that route by instantiating the same delegation
        // for the borrowed vector owner. The explicitly borrowed RHS
        // continues to compare the owner itself.
        let borrowed_owner = left == f.owner
            && (matches!(&args[1],Type::Path(p) if p.path.is_ident("str") || p.path.is_ident(f.name))
                || matches!(&args[1], Type::Slice(_)));
        let a = if borrowed_owner { format!("&'a {left}") } else { operand(f, text, &args[0])? };
        let b = operand(f, text, &args[1])?;
        // &View also got PartialEq<&R> / PartialOrd<&R> from core's
        // blanket impls for references. Keep them when R is sized, even
        // if R is itself a reference. Repeat the checked macro call with
        // the same cfg and attributes. Unsized RHS operands already
        // project to a borrow. The comparison bodies stay in the macro.
        let mut rhs = vec![b];
        if left == f.name
            && !matches!(&args[1], Type::Slice(_))
            && !matches!(&args[1],Type::Path(p) if p.path.is_ident("str") || p.path.is_ident(f.name))
        {
            rhs.push(format!("&'a {}", rhs[0]));
        }
        let mut rendered = Vec::new();
        for b in rhs {
            let key = (tr, tokens(&a)?, tokens(&b)?);
            if let Some(previous) = seen.insert(key, name) {
                ensure!(previous == name, "different comparison implementations project to the same pair");
                continue;
            }
            let mut one = Changes::default();
            if left != a {
                one.set(&args[0], a.clone());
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
    Ok(count)
}
