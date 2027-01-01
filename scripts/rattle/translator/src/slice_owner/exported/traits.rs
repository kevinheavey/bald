//! Traits whose target used to be unsized need a by-value result at
//! the original borrow lifetime. Keep their method bodies and move only
//! the interface to a local, nominal companion.
use super::{Changes, Family, File, coords, part, tokens};
use anyhow::{Context, Result, bail, ensure};
use std::collections::BTreeSet;
use syn::{ImplItem, ItemImpl, Type, spanned::Spanned, visit::Visit};

struct SiteTypes<'a> {
    family: &'a Family<'a>,
    text: &'a str,
    sites: &'a File,
    edits: Changes,
    comparison: bool,
    cow: bool,
}
impl SiteTypes<'_> {
    fn nominal(&self, t: &Type) -> bool {
        self.sites.paths.contains(&coords(t))
    }
}
impl<'ast> Visit<'ast> for SiteTypes<'_> {
    fn visit_expr_index(&mut self, i: &'ast syn::ExprIndex) {
        if self.sites.indices.contains_key(&coords(i))
            && matches!(&*i.expr,syn::Expr::Path(p) if p.path.is_ident("self"))
        {
            self.edits.set(i, format!("{}::index(self, {})", self.family.carrier("Index"), part(self.text, &*i.index)));
        } else {
            syn::visit::visit_expr_index(self, i);
        }
    }
    fn visit_type(&mut self, t: &'ast Type) {
        match t {
            Type::Reference(r) if self.nominal(&r.elem) => {
                let life = r.lifetime.as_ref().map_or("'_", |l| part(self.text, l));
                let prefix = if self.comparison { "&" } else { "" };
                self.edits.set(t, format!("{prefix}{}", self.family.view(r.mutability.is_some(), life)));
            }
            Type::Path(p)
                if let Some(last) = p.path.segments.last()
                    && let syn::PathArguments::AngleBracketed(args) = &last.arguments
                    && matches!(args.args.last(),Some(syn::GenericArgument::Type(ty)) if self.nominal(ty))
                    && (last.ident == "Box" || last.ident == "Cow") =>
            {
                if last.ident == "Box" {
                    self.edits.set(t, self.family.carrier("Owned"));
                } else if let Some(syn::GenericArgument::Lifetime(l)) = args.args.first() {
                    self.cow = true;
                    self.edits.set(t, format!("{}<{}>", self.family.carrier("Cow"), part(self.text, l)));
                }
            }
            _ if self.nominal(t) => self.edits.set(t, self.family.view(false, "'_")),
            _ => syn::visit::visit_type(self, t),
        }
    }
}

fn single_arg(path: &syn::Path) -> Option<&Type> {
    let syn::PathArguments::AngleBracketed(a) = &path.segments.last()?.arguments else { return None };
    let syn::GenericArgument::Type(t) = a.args.first()? else { return None };
    (a.args.len() == 1).then_some(t)
}

pub(super) fn convert(
    f: &Family<'_>,
    text: &str,
    item: &ItemImpl,
    tr: &str,
    sites: &File,
    rules: &mut BTreeSet<String>,
) -> Result<String> {
    let Some((None, path, _)) = &item.trait_ else { bail!("missing byte trait") };
    ensure!(
        item.unsafety.is_none()
            && item.defaultness.is_none()
            && item.attrs.iter().all(|a| a.path().is_ident("cfg") || a.path().is_ident("doc")),
        "unexpected attributes on byte trait"
    );
    let mut types = SiteTypes {
        family: f,
        text,
        sites,
        edits: Changes::default(),
        comparison: matches!(tr, "core::cmp::PartialEq" | "core::cmp::PartialOrd" | "core::cmp::Ord"),
        cow: false,
    };
    let shared = f.view(false, "'_");
    let unique = f.view(true, "'_");
    let owned = f.carrier("Owned");
    let self_view = types.nominal(&item.self_ty);
    let target = single_arg(path);
    let target_view = target.is_some_and(|ty| types.nominal(ty));
    let mut copies = Vec::new();
    let mut subject = shared.clone();
    let mut whole = false;
    let mut projection = String::new();
    let mut mutable = false;
    let mut associated = None;
    match tr {
        "alloc::borrow::ToOwned" => {
            // The shared value is Copy, so Rust's blanket ToOwned would
            // clone the view. Keep the original copying body as an inherent
            // method and retain its original Owned result type.
            ensure!(self_view && item.generics.params.is_empty(), "unsupported owned conversion");
            let [ImplItem::Type(_), ImplItem::Fn(method)] = item.items.as_slice() else {
                bail!("unexpected ToOwned body")
            };
            let name = &f.owner;
            ensure!(
                method.sig.ident == "to_owned"
                    && sites.targets.get(&item.impl_token.span.byte_range().start).map(String::as_str)
                        == Some("core::convert::From::from")
                    && tokens(part(text, &method.block))? == tokens(&format!("{{{name}::from(self)}}"))?,
                "non-forwarding owned conversion"
            );
            let mut change = Changes::default();
            change.0.push((
                method.sig.fn_token.span.byte_range().start..method.sig.fn_token.span.byte_range().start,
                "pub ".into(),
            ));
            let [syn::Stmt::Expr(syn::Expr::Call(c), None)] = method.block.stmts.as_slice() else {
                bail!("missing owned conversion")
            };
            change.set(&c.args[0], "*self");
            return Ok(format!("impl {shared} {{ {} }}", change.render(text, method.span().byte_range())?));
        }
        "core::ops::deref::Deref" => {
            ensure!(self_view, "unexpected byte Deref");
            let [ImplItem::Type(_), ImplItem::Fn(m)] = item.items.as_slice() else { bail!("unexpected Deref members") };
            ensure!(
                tokens(part(text, &m.block))? == tokens(&format!("{{&self.{}}}", f.field))?,
                "nontrivial byte Deref"
            );
            copies.extend([&unique, &owned]);
        }
        "core::ops::deref::DerefMut" => {
            ensure!(self_view, "unexpected byte DerefMut");
            subject = unique.clone();
            copies.push(&owned);
        }
        "core::ops::index::Index" | "core::ops::index::IndexMut" => {
            ensure!(self_view, "non-view indexing");
            mutable = tr.ends_with("IndexMut");
            let arg = target.context("missing byte index")?;
            if mutable {
                subject = unique.clone();
                copies.push(&owned);
            } else {
                copies.extend([&unique, &owned]);
            }
            if !matches!(arg,Type::Path(p) if p.path.is_ident("usize")) {
                let Type::Path(p) = arg else { bail!("unsupported byte range index") };
                let which = p.path.segments.last().unwrap().ident.to_string();
                ensure!(
                    matches!(
                        which.as_str(),
                        "Range" | "RangeTo" | "RangeFrom" | "RangeInclusive" | "RangeToInclusive" | "RangeFull"
                    ),
                    "unsupported range {which}"
                );
                whole = which == "RangeFull";
                let mode = if mutable { "IndexMut" } else { "Index" };
                rules.insert(mode.into());
                types.edits.set(path, format!("{}<{}>", f.carrier(mode), part(text, arg)));
                if !mutable {
                    let Some(ImplItem::Type(t)) = item.items.first() else { bail!("missing slice output") };
                    ensure!(t.ident == "Output" && types.nominal(&t.ty), "unexpected index output");
                    associated = Some(t.span().byte_range());
                    let [_, ImplItem::Fn(method)] = item.items.as_slice() else { bail!("unexpected range methods") };
                    ensure!(
                        method.sig.ident == "index"
                            && method.sig.inputs.len() == 2
                            && tokens(part(text, &method.sig.inputs[0]))? == tokens("&self")?,
                        "unexpected Index receiver"
                    );
                    // A shared input can be copied into its range method.
                    // Use exactly the original range body. In particular an
                    // inclusive range may inspect *both* original endpoints.
                    rules.insert("Slice".into());
                    let by_value = f.carrier("Slice");
                    let receiver = f.view(false, "'__bald");
                    let index = part(text, arg);
                    let parameter = part(text, &method.sig.inputs[1]);
                    let body = part(text, &method.block);
                    projection = format!(
                        "\nimpl<'__bald> {by_value}<'__bald, {index}> for {receiver} {{
                            #[inline] fn index(self, {parameter}) -> {receiver} {body}
                        }}\n"
                    );
                }
            }
        }
        "core::convert::AsRef" | "core::borrow::Borrow" | "core::convert::AsMut" | "core::borrow::BorrowMut" => {
            mutable = tr.ends_with("Mut");
            if target_view {
                let name = tr.rsplit("::").next().unwrap();
                rules.insert(name.into());
                types.edits.set(path, f.carrier(name));
                whole = self_view;
            } else {
                ensure!(
                    self_view && tokens(part(text, target.context("missing borrow target")?))? == tokens("[u8]")?,
                    "unexpected borrowed representation"
                );
                if mutable {
                    subject = unique.clone();
                    copies.push(&owned);
                } else {
                    copies.extend([&unique, &owned]);
                    let [ImplItem::Fn(m)] = item.items.as_slice() else { bail!("indirect slice accessor") };
                    let body = part(text, &m.block);
                    ensure!(
                        tokens(body)? == tokens(&format!("{{ self.{}() }}", f.access))?,
                        "non-forwarding slice accessor"
                    );
                    // Borrow the original storage, even if the reference
                    // itself is held by a short-lived local or a closure.
                    let name = &m.sig.ident;
                    let ty = f.view(false, "'a");
                    projection = format!(
                        "\nimpl<'a> {ty} {{ #[doc(hidden)] #[inline] pub fn __bald_{name}(self) -> &'a [u8] {body} }}\n"
                    );
                }
            }
        }
        "core::cmp::PartialEq"
        | "core::cmp::PartialOrd"
        | "core::cmp::Eq"
        | "core::cmp::Ord"
        | "core::fmt::Display"
        | "core::fmt::Debug"
        | "core::hash::Hash"
        | "core::default::Default"
        | "core::convert::From"
        | "core::convert::TryFrom"
        | "core::clone::Clone"
        | "core::iter::traits::collect::FromIterator" => {
            types.visit_path(path);
        }
        _ => bail!("unsupported byte view trait {tr}"),
    }
    if self_view {
        types.edits.set(&item.self_ty, &subject);
    } else {
        types.visit_type(&item.self_ty);
    }
    for member in &item.items {
        if Some(member.span().byte_range()) == associated {
            types.edits.set(member, "");
            continue;
        }
        types.visit_impl_item(member);
        if let ImplItem::Fn(m) = member {
            if whole {
                ensure!(tokens(part(text, &m.block))? == tokens("{self}")?, "unexpected whole view body");
                let value = if mutable {
                    format!("{{{}::{}(&mut self.{})}}", f.name, f.unique, f.field)
                } else {
                    format!("{{{}::{}(&self.{})}}", f.name, f.shared, f.field)
                };
                types.edits.set(&m.block, value);
            }
            if types.cow {
                ensure!(f.vector.cow && tr == "core::convert::From", "unexpected byte Cow implementation");
                rules.insert("Cow".into());
                let Some(syn::Stmt::Expr(syn::Expr::Call(c), None)) = m.block.stmts.last() else {
                    bail!("non-constructor cow conversion")
                };
                let syn::Expr::Path(p) = &*c.func else { bail!("indirect cow conversion") };
                let variant = &p.path.segments.last().unwrap().ident;
                ensure!(
                    p.path.segments.len() == 2
                        && p.path.segments[0].ident == "Cow"
                        && (variant == "Owned" || variant == "Borrowed"),
                    "unexpected cow variant"
                );
                ensure!(c.args.len() == 1, "expected one Cow payload");
                let argument = part(text, &c.args[0]);
                let payload = if variant == "Borrowed" {
                    format!("({argument}).{}()", f.access)
                } else {
                    format!("({argument}).{}()", f.vector.op("unwrap"))
                };
                types.edits.set(c, format!("{}(::alloc::borrow::Cow::{variant}({payload}))", f.carrier("Cow")));
            }
        }
    }
    let range = item.span().byte_range();
    for (&(lo, hi), callee) in &sites.arguments {
        if !range.contains(&lo) {
            continue;
        }
        if tr == "core::fmt::Display" && &text[lo..hi] == "self" {
            types.edits.0.push((lo..hi, "*self".into()));
        } else if callee.ends_with(&format!("::{}", f.access)) && tr == "core::convert::From" {
            let prefix = format!("{}::{}(", f.name, f.access);
            let start = lo.checked_sub(prefix.len()).context("missing byte accessor")?;
            ensure!(text[start..lo] == prefix, "unrecognized byte accessor");
            types.edits.0.push((start..lo, format!("{}::{}(", f.carrier("Shared"), f.access)));
        }
    }
    let template = types.edits.render(text, range)?;
    let mut result = template.clone();
    result.push_str(&projection);
    for ty in copies {
        // Only specialize the receiver, retaining the borrowed result.
        let pattern = format!("for {subject}");
        ensure!(template.matches(&pattern).count() == 1, "ambiguous companion receiver");
        result.push('\n');
        result.push_str(&template.replacen(&pattern, &format!("for {ty}"), 1));
    }
    Ok(result)
}

pub(super) fn support(f: &Family<'_>, rules: &BTreeSet<String>, module: &mut String, root: &mut String) -> Result<()> {
    let shared = f.view(false, "'_");
    let unique = f.view(true, "'_");
    for rule in rules {
        let name = f.carrier(rule);
        let name = name.strip_prefix("crate::").unwrap();
        let (generics, signature) = match rule.as_str() {
            "Index" => ("<I>", format!("fn index(&self, index:I)->{shared}")),
            "Slice" => ("<'a,I>", format!("fn index(self, index:I)->{}", f.view(false, "'a"))),
            "IndexMut" => ("<I>", format!("fn index_mut(&mut self, index:I)->{unique}")),
            "AsRef" => ("", format!("fn as_ref(&self)->{shared}")),
            "AsMut" => ("", format!("fn as_mut(&mut self)->{unique}")),
            "Borrow" => ("", format!("fn borrow(&self)->{shared}")),
            "BorrowMut" => ("", format!("fn borrow_mut(&mut self)->{unique}")),
            "Cow" => {
                let owner = &f.owner;
                let wrap = f.vector.op("wrap");
                let project = f.vector.op("mutable");
                let view = f.name;
                let borrow = f.shared;
                let as_ref = f.carrier("AsRef");
                root.push_str(&format!(
                    "
#[doc(hidden)]
#[derive(Clone)]
#[repr(transparent)]
pub struct {name}<'a>(pub(crate) ::alloc::borrow::Cow<'a, [u8]>);
impl ::core::ops::Deref for {name}<'_> {{
    type Target = [u8];
    #[inline]
    fn deref(&self) -> &[u8] {{ &self.0 }}
}}
impl {name}<'_> {{
    #[inline] pub fn into_owned(self) -> {owner} {{ {owner}::{wrap}(self.0.into_owned()) }}
    #[inline] pub fn to_mut(&mut self) -> &mut {owner} {{ {owner}::{project}(self.0.to_mut()) }}
}}
impl {as_ref} for {name}<'_> {{
    #[inline] fn as_ref(&self) -> {shared} {{ {view}::{borrow}(&self.0) }}
}}
"
                ));
                for tr in ["Debug", "Display"] {
                    root.push_str(&format!(
                        "
impl ::core::fmt::{tr} for {name}<'_> {{
    fn fmt(&self, f:&mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {{
        ::core::fmt::{tr}::fmt(&{view}::{borrow}(&self.0),f)
    }}
}}
"
                    ));
                }
                continue;
            }
            _ => bail!("unknown byte trait {rule}"),
        };
        root.push_str(&format!("\n#[doc(hidden)] pub trait {name}{generics} {{ {signature}; }}\n"));
    }
    let field = &f.field;
    let access = f.access;
    for ty in [unique, f.carrier("Owned")] {
        module.push_str(&format!(
            "\nimpl {ty} {{ #[inline] pub(crate) fn {access}(&self) -> &[u8] {{ &self.{field} }} }}\n"
        ));
    }
    Ok(())
}
