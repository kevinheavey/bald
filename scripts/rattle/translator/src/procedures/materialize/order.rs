//! A builtin derive after a procedural one expands before the detached
//! items in the destination. Only commute exact builtin impls past
//! anonymous checks and empty marker impls on the same root-level type.
//! Never sort arbitrary items, methods, statements or allocations.
use super::{replace, tokens};
use anyhow::{Context, Result, ensure};
use std::ops::Range;
use syn::{Item, Type, spanned::Spanned};

#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize)]
pub(super) struct Method {
    owner: String,
    name: String,
}

fn target(implementation: &syn::ItemImpl) -> Option<String> {
    let Type::Path(ty) = implementation.self_ty.as_ref() else { return None };
    if ty.qself.is_some()
        || !implementation.generics.params.is_empty()
        || implementation.generics.where_clause.is_some()
    {
        return None;
    }
    Some(ty.path.get_ident()?.to_string())
}

fn builtin(item: &Item) -> Option<(String, Option<&'static str>)> {
    let Item::Impl(imp) = item else { return None };
    let [attr] = imp.attrs.as_slice() else { return None };
    if !attr.path().is_ident("automatically_derived")
        || !matches!(attr.meta, syn::Meta::Path(_))
        || imp.unsafety.is_some()
        || imp.defaultness.is_some()
    {
        return None;
    }
    let (None, path, _) = imp.trait_.as_ref()? else { return None };
    if path.leading_colon.is_none() || path.segments.iter().any(|s| !s.arguments.is_none()) {
        return None;
    }
    let names = path.segments.iter().map(|s| s.ident.to_string()).collect::<Vec<_>>();
    let method = match names.join("::").as_str() {
        "core::fmt::Debug" => Some("fmt"),
        "core::cmp::PartialEq" => Some("eq"),
        "core::cmp::Eq" => Some("assert_fields_are_eq"),
        "core::marker::StructuralPartialEq" => None,
        _ => return None,
    };
    match (method, imp.items.as_slice()) {
        (Some(m), [syn::ImplItem::Fn(f)]) if f.sig.ident == m => (),
        (None, []) => (),
        _ => return None,
    }
    Some((target(imp)?, method))
}

fn check(item: &Item, owner: &str) -> bool {
    match item {
        Item::Impl(imp) => {
            imp.attrs.is_empty()
                && imp.items.is_empty()
                && matches!(imp.trait_, Some((None, _, _)))
                && target(imp).as_deref() == Some(owner)
        }
        Item::Const(c) if c.ident == "_" && c.attrs.is_empty() => match &*c.ty {
            Type::Tuple(t) => t.elems.is_empty(),
            Type::BareFn(f) => {
                f.inputs.is_empty()
                    && matches!(f.output, syn::ReturnType::Default)
                    && f.variadic.is_none()
                    && f.abi.is_none()
                    && f.unsafety.is_none()
            }
            _ => false,
        },
        _ => false,
    }
}

pub(super) fn align(before: &str, after: &str) -> Result<(String, Vec<Method>)> {
    let left = syn::parse_file(before)?.items;
    let right = syn::parse_file(after)?.items;
    ensure!(left.len() == right.len(), "changed number of expanded items");
    let mut edits = vec![];
    let mut methods = vec![];
    let mut i = 0;
    while i < left.len() {
        let Some((owner, _)) = builtin(&right[i]) else {
            i += 1;
            continue;
        };
        let mut j = i;
        while j < left.len() && check(&left[j], &owner) {
            j += 1
        }
        if j == i {
            i += 1;
            continue;
        }
        ensure!(left[i..j].iter().any(|x| matches!(x, Item::Impl(_))), "missing marker impl");
        let mut k = j;
        while let Some((name, method)) = left.get(k).and_then(builtin) {
            if name != owner {
                break;
            }
            let dest = &right[i + (k - j)];
            ensure!(
                before[left[k].span().byte_range()] == after[dest.span().byte_range()],
                "changed derived impl of {name}"
            );
            if let Some(m) = method {
                methods.push(Method { owner: name, name: m.to_string() });
            }
            k += 1;
        }
        ensure!(k > j, "missing derived impl of {owner}");
        let start = left[i].span().byte_range().start;
        let middle = left[j].span().byte_range().start;
        let end = left[k - 1].span().byte_range().end;
        edits.push((start..end, format!("{} {}", &before[middle..end], &before[start..middle])));
        i = k;
    }
    ensure!(!methods.is_empty(), "unmatched tokens");
    Ok((tokens(&replace(before, edits)?)?, methods))
}

// The pinned compiler emits an impl's method followed by any local
// allocations and promoted constants. Keep these bytes together, including
// the source coordinate, every basic block and the original allocation IDs.
fn body(text: &str, method: &Method) -> Result<Range<usize>> {
    let signature = format!(">::{}(_1: &{}", method.name, method.owner);
    let mut options = text.match_indices("\n\nfn <impl at ").filter_map(|(offset, _)| {
        let line = text[offset + 2..].lines().next()?;
        let (prefix, rest) = line.split_once(&signature)?;
        if !rest.starts_with([',', ')']) {
            return None;
        }
        let promoted = format!("const {}>::{}::promoted[", prefix.strip_prefix("fn ")?, method.name);
        Some((offset, promoted))
    });
    let (start, promoted) = options.next().context("missing MIR for moved derive")?;
    ensure!(options.next().is_none(), "multiple MIR bodies for one moved derive");
    let mut pos = start;
    loop {
        pos += text[pos..].find("\n}").context("incomplete derive body")? + 2;
        let Some(tail) = text[pos..].strip_prefix("\n\n") else { break };
        let alloc = tail
            .strip_prefix("alloc")
            .and_then(|s| s.split_once(" (size: "))
            .is_some_and(|(n, _)| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()));
        if !alloc && !tail.starts_with(&promoted) {
            break;
        }
    }
    Ok(start..pos)
}

pub(super) fn verify_mir(before: &str, after: &str, methods: &[Method], messages: &[String]) -> Result<()> {
    if methods.is_empty() {
        return super::assertion::compare_mir(before, after, messages);
    }
    // The first item immediately follows rustc's comment header. Give it
    // the same separator as the others, retaining the entire header.
    fn separated(text: &str) -> String {
        let n = text.split_inclusive('\n').take_while(|s| s.starts_with("//")).map(str::len).sum::<usize>();
        let mut out = text.to_owned();
        if n > 0 {
            out.insert(n, '\n')
        }
        out
    }
    let before = separated(before);
    let after = separated(after);
    let (mut left, mut right) = (vec![], vec![]);
    for method in methods {
        let a = body(&before, method).with_context(|| format!("original {method:?}"))?;
        let b = body(&after, method).with_context(|| format!("detached {method:?}"))?;
        ensure!(before[a.clone()] == after[b.clone()], "changed MIR for moved derive {method:?}");
        left.push((a, String::new()));
        right.push((b, String::new()));
    }
    super::assertion::compare_mir(&replace(&before, left)?, &replace(&after, right)?, messages)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_named_methods_can_cross_marker_checks() -> Result<()> {
        let checks = "const _: () = (); unsafe impl Flag for S {}";
        let fmt = "#[automatically_derived] impl ::core::fmt::Debug for S {fn fmt(&self) { work() }}";
        let a = tokens(&format!("{checks} {fmt}"))?;
        let b = tokens(&format!("{fmt} {checks}"))?;
        let (aligned, methods) = align(&a, &b)?;
        assert_eq!(aligned, b);
        assert!(align(&a, &b.replace("work", "something")).is_err());
        for bad in ["unsafe impl Flag for Other {}", "impl Flag for S { fn effect(){} }", "const X: () = ();"] {
            assert!(align(&tokens(&format!("{bad} {fmt}"))?, &tokens(&format!("{fmt} {bad}"))?).is_err());
        }
        let method = "\nfn <impl at file:3>::fmt(_1: &S, _2: &mut F) -> () {\n    return;\n}\n\nalloc4 (size: 2, align: 1) {\n    61 62\n}";
        let a = format!("root\n\ncheck\n{method}\n\nfollowing");
        let b = format!("root\n{method}\n\ncheck\n\nfollowing");
        verify_mir(&a, &b, &methods, &[])?;
        for (from, to) in [("61 62", "61 61"), ("return", "resume"), ("file:3", "file:4"), ("check", "missing")] {
            assert!(verify_mir(&a, &b.replace(from, to), &methods, &[]).is_err());
        }
        Ok(())
    }
}
