//! Match complete routine bodies before substituting the three carriers.
//! The compiler separately checks method identity, visibility and layout.
use super::{Context, Result, Sites, bail, ensure};
use proc_macro2::TokenStream;
use std::ops::Range;
use syn::{FnArg, ImplItem, ImplItemFn, Item, Pat, ReturnType, spanned::Spanned};

type Edit = (Range<usize>, String);

fn same(actual: &str, expected: &str) -> bool {
    let tokens = |src: &str| src.parse::<TokenStream>().ok().map(|t| t.to_string());
    tokens(actual).is_some_and(|a| tokens(expected).is_some_and(|b| a == b))
}

fn part<'a>(text: &'a str, s: &impl Spanned) -> Result<&'a str> {
    text.get(s.span().byte_range()).context("invalid slice wrapper source span")
}

fn visibility<'a>(text: &'a str, v: &syn::Visibility) -> Result<&'a str> {
    if matches!(v, syn::Visibility::Inherited) { Ok("") } else { part(text, v) }
}

struct Shape<'a> {
    text: &'a str,
    sites: &'a Sites,
    name: String,
    field: String,
    shared: String,
    unique: String,
    owned: String,
}

impl Shape<'_> {
    fn matches(&self, actual: &str, expected: &str) -> bool {
        same(actual, &expected.replace("@type", &self.name)) || same(actual, &expected.replace("@type", "Self"))
    }

    fn method(&self, m: &ImplItemFn, role: &str, edits: &mut Vec<Edit>) -> Result<Option<String>> {
        let text = self.text;
        let sig = &m.sig;
        ensure!(
            sig.asyncness.is_none()
                && sig.unsafety.is_none()
                && sig.constness.is_none()
                && sig.abi.is_none()
                && sig.variadic.is_none()
                && sig.generics.where_clause.is_none()
                && sig.inputs.len() == 1
                && m.defaultness.is_none(),
            "unsupported slice owner signature"
        );
        for attr in &m.attrs {
            let path = attr.path();
            ensure!(
                path.is_ident("doc")
                    || path.is_ident("inline")
                    || (path.is_ident("cfg") && matches!(role, "own" | "release")),
                "unsupported slice owner method attribute"
            );
        }
        let arg = &sig.inputs[0];
        let ReturnType::Type(_, out) = &sig.output else { bail!("missing carrier return type") };
        let shared = &self.shared;
        let unique = &self.unique;
        let owned = &self.owned;
        let field = &self.field;
        if role == "access" {
            ensure!(
                sig.generics.params.is_empty()
                    && same(part(text, arg)?, "&self")
                    && same(part(text, out)?, "&[u8]")
                    && same(part(text, &m.block)?, &format!("{{ &self.{field} }}")),
                "unexpected slice owner accessor"
            );
            let span = m.span().byte_range();
            let prefix = &text[span.start..sig.span().byte_range().start];
            let name = &sig.ident;
            let method = format!("{prefix}fn {name}(self) -> &'__bald [u8] {{ self.{field} }}");
            edits.push((span, String::new()));
            return Ok(Some(format!("\nimpl<'__bald> {shared}<'__bald> {{\n{method}\n}}\n")));
        }
        let FnArg::Typed(input) = arg else { bail!("receiver on slice constructor") };
        let Pat::Ident(binding) = &*input.pat else { bail!("complex slice owner argument") };
        ensure!(
            input.attrs.is_empty()
                && binding.attrs.is_empty()
                && binding.by_ref.is_none()
                && binding.mutability.is_none()
                && binding.subpat.is_none(),
            "unsupported slice owner binding"
        );
        let x = &binding.ident;
        let body = part(text, &m.block)?;
        let old_arg = part(text, &input.ty)?;
        let old_result = part(text, out)?;
        let mut input_change = None;
        let (result, new_body) = match role {
            "borrow" | "borrow_mut" => {
                ensure!(sig.generics.params.len() == 1, "expected one byte input parameter");
                let Some(syn::GenericParam::Type(param)) = sig.generics.params.first() else {
                    bail!("expected one byte input parameter")
                };
                let p = &param.ident;
                let (inner, mutability, tr, op, ty) = if role == "borrow" {
                    ("shared", "", "AsRef", "as_ref", shared)
                } else {
                    ("unique", "mut ", "AsMut", "as_mut", unique)
                };
                let target = &self.sites.methods[inner].0;
                ensure!(
                    param.attrs.is_empty()
                        && param.default.is_none()
                        && param.bounds.len() == 2
                        && same(part(text, &param.bounds[0])?, "?Sized")
                        && same(part(text, &param.bounds[1])?, &format!("{tr}<[u8]>"))
                        && same(old_arg, &format!("&{mutability}{p}"))
                        && self.matches(old_result, &format!("&{mutability}@type"))
                        && self.matches(body, &format!("{{ @type::{target}({x}.{op}()) }}")),
                    "unexpected generic slice constructor"
                );
                (format!("{ty}<'_>"), None)
            }
            "shared" | "unique" => {
                let (mutability, pointer, ty) =
                    if role == "shared" { ("", "const", shared) } else { ("mut ", "mut", unique) };
                let expected = format!("{{unsafe{{&{mutability}*({x} as *{pointer} [u8] as *{pointer} @type)}}}}");
                ensure!(
                    sig.generics.params.is_empty()
                        && same(old_arg, &format!("&{mutability}[u8]"))
                        && self.matches(old_result, &format!("&{mutability}@type"))
                        && self.matches(body, &expected),
                    "unexpected raw slice conversion"
                );
                (format!("{ty}<'_>"), Some(format!("{{ {ty} {{ {field}: {x} }} }}")))
            }
            "own" | "release" => {
                let (source, target) = if role == "own" { ("[u8]", "@type") } else { ("@type", "[u8]") };
                let inferred = format!("{{unsafe{{Box::from_raw(Box::into_raw({x}) as _)}}}}");
                let explicit = inferred.replace("as _", &format!("as *mut {target}"));
                ensure!(
                    sig.generics.params.is_empty()
                        && self.matches(old_arg, &format!("Box<{source}>"))
                        && self.matches(old_result, &format!("Box<{target}>"))
                        && (self.matches(body, &inferred) || self.matches(body, &explicit)),
                    "unexpected raw box transfer"
                );
                if role == "own" {
                    (owned.clone(), Some(format!("{{ {owned} {{ {field}: {x} }} }}")))
                } else {
                    input_change = Some(owned.clone());
                    ("Box<[u8]>".to_owned(), Some(format!("{{ {x}.{field} }}")))
                }
            }
            _ => bail!("unknown slice owner role"),
        };
        if let Some(ty) = input_change {
            edits.push((input.ty.span().byte_range(), ty))
        }
        edits.push((out.span().byte_range(), result));
        if let Some(body) = new_body {
            edits.push((m.block.span().byte_range(), body))
        }
        Ok(None)
    }
}

pub(super) fn translate(text: &str, sites: &Sites) -> Result<String> {
    let file = syn::parse_file(text)?;
    let (path, byte) = &sites.decl;
    let item = file
        .items
        .iter()
        .find_map(|i| match i {
            Item::Struct(s) if s.ident.span().byte_range().start == *byte => Some(s),
            _ => None,
        })
        .context("expected a top-level slice owner in its module file")?;
    let name = item.ident.to_string();
    let mut repr = None;
    for attr in &item.attrs {
        if !attr.path().is_ident("doc") {
            ensure!(
                same(part(text, attr)?, "#[repr(transparent)]") && repr.replace(attr.span().byte_range()).is_none(),
                "unexpected slice owner attribute"
            );
        }
    }
    let repr = repr.context("missing transparent representation")?;
    ensure!(
        item.generics.params.is_empty() && item.generics.where_clause.is_none() && item.fields.len() == 1,
        "invalid slice owner"
    );
    let field = item.fields.iter().next().unwrap();
    ensure!(field.attrs.is_empty() && same(part(text, &field.ty)?, "[u8]"), "expected an unmodified byte slice field");
    let field_name = field.ident.as_ref().context("missing named byte field")?.to_string();
    ensure!(!name.starts_with("r#") && !field_name.starts_with("r#"), "raw slice identifier");
    let shape = Shape {
        text,
        sites,
        shared: format!("__BaldShared{name}"),
        unique: format!("__BaldUnique{name}"),
        owned: format!("__BaldOwned{name}"),
        field: field_name,
        name,
    };
    let (name, field_name) = (&shape.name, &shape.field);
    let (shared, unique, owned) = (&shape.shared, &shape.unique, &shape.owned);
    ensure!([shared, unique, owned].iter().all(|s| !text.contains(s.as_str())), "slice carrier name already in use");
    let vis = visibility(text, &item.vis)?;
    let fv = visibility(text, &field.vis)?;
    let types = format!(
        r#"enum {name} {{}}
#[repr(transparent)]
#[derive(Clone, Copy)]
{vis} struct {shared}<'__bald> {{ {fv} {field_name}: &'__bald [u8] }}
#[repr(transparent)]
{vis} struct {unique}<'__bald> {{ {fv} {field_name}: &'__bald mut [u8] }}
#[repr(transparent)]
{vis} struct {owned} {{ {fv} {field_name}: Box<[u8]> }}"#
    );
    let start = item.struct_token.span.byte_range().start;
    let mut edits = vec![(repr, String::new()), (start..item.span().byte_range().end, types)];
    let owner = file
        .items
        .iter()
        .find_map(|i| match i {
            Item::Impl(i)
                if &sites.implementation.0 == path
                    && i.impl_token.span.byte_range().start == sites.implementation.1 =>
            {
                Some(i)
            }
            _ => None,
        })
        .context("expected a direct owner implementation in the type's module file")?;
    ensure!(
        owner.trait_.is_none()
            && owner.unsafety.is_none()
            && owner.defaultness.is_none()
            && owner.generics.params.is_empty()
            && owner.generics.where_clause.is_none()
            && owner.attrs.iter().all(|a| a.path().is_ident("doc"))
            && same(part(text, &owner.self_ty)?, name)
            && owner.items.len() == sites.methods.len(),
        "expected only resolved slice methods"
    );
    let mut accessor = None;
    for member in &owner.items {
        let ImplItem::Fn(method) = member else { bail!("unsupported slice owner implementation item") };
        let ident = &method.sig.ident;
        let (role, _) = sites
            .methods
            .iter()
            .find(|(_, (n, (file, offset)))| file == path && ident == n && ident.span().byte_range().start == *offset)
            .context("unresolved slice method")?;
        if let Some(m) = shape.method(method, role, &mut edits)? {
            ensure!(accessor.replace(m).is_none(), "duplicate slice accessor");
        }
    }
    let end = owner.span().byte_range().end;
    edits.push((end..end, accessor.context("no slice accessor")?));
    edits.sort_by_key(|(r, _)| r.start);
    let mut output = text.to_owned();
    let mut previous = text.len();
    for (range, content) in edits.into_iter().rev() {
        ensure!(range.end <= previous && text.get(range.clone()).is_some(), "overlapping slice owner edits");
        previous = range.start;
        output.replace_range(range, &content);
    }
    Ok(output)
}
