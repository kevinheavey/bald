//! Preserve implementation bodies, declaration order, and source lines.
//! A PhantomData *type argument* gives derives unconditional equality
//! on the new parameter. Adding a field would affect layout and traits.
use super::{evidence::Family, *};
use std::ops::Range;
use syn::{Item, ItemStruct, ItemTrait, TraitItem, Type, spanned::Spanned};

mod shapes;
use shapes::*;

const TAG: &str = "__RtAssociatedTag";
const DATA: &str = "__RtAssociatedData";
const STORAGE: &str = "__RtAssociatedStorage";
const MARK: &str = "::core::marker::PhantomData";

fn fragment(text: &str, v: &impl Spanned) -> Result<String> {
    let piece = text.get(v.span().byte_range()).context("invalid declaration span")?;
    ensure!(
        !piece.is_empty() && !piece.contains(['\r', '\n', '#', '!']) && !piece.contains("/*") && !piece.contains("//"),
        "cannot preserve record declaration text"
    );
    Ok(piece.to_owned())
}

#[derive(Default)]
struct Changes(BTreeMap<(usize, usize), String>);
impl Changes {
    fn add(&mut self, range: Range<usize>, new: String) -> Result<()> {
        ensure!(
            !new.contains(['\r', '\n']) && self.0.insert((range.start, range.end), new).is_none(),
            "overlapping record edits"
        );
        Ok(())
    }
    fn put(&mut self, text: &str, v: &impl Spanned, new: String) -> Result<()> {
        fragment(text, v)?;
        self.add(v.span().byte_range(), new)
    }
    fn finish(self, text: &str) -> Result<(String, Vec<Value>)> {
        let mut limit = text.len();
        let mut out = text.to_owned();
        let mut sites = Vec::new();
        for ((a, b), to) in self.0.into_iter().rev() {
            let old = text.get(a..b).context("invalid record range")?;
            ensure!(
                b <= limit && !old.contains(['\n', '\r']) && !old.contains("/*") && !old.contains("//"),
                "overlapping or multiline record header"
            );
            out.replace_range(a..b, &to);
            limit = a;
            sites.push(json!({"byte":a,"original":old,"replacement":to}));
        }
        sites.reverse();
        Ok((out, sites))
    }
}

fn record(file: &syn::File, pos: usize) -> Result<&ItemStruct> {
    file.items
        .iter()
        .find_map(|i| match i {
            Item::Struct(s) if s.ident.span().byte_range().start == pos => Some(s),
            _ => None,
        })
        .context("expected a module-level record")
}

fn field(item: &ItemStruct, pos: usize) -> Result<&syn::Field> {
    item.fields
        .iter()
        .find(|f| f.ident.as_ref().is_some_and(|n| n.span().byte_range().start == pos))
        .context("missing resolved record field")
}

fn member(t: &ItemTrait, byte: usize) -> Result<&syn::TraitItemType> {
    let ty = t
        .items
        .iter()
        .find_map(|m| match m {
            TraitItem::Type(v) if v.ident.span().byte_range().start == byte => Some(v),
            _ => None,
        })
        .context("missing associated member")?;
    ensure!(
        ty.generics.params.is_empty()
            && ty.generics.where_clause.is_none()
            && ty.default.is_none()
            && ty.bounds.len() == 1,
        "unexpected associated type signature"
    );
    Ok(ty)
}

fn alias(
    text: &str,
    changes: &mut Changes,
    s: &ItemStruct,
    owner: &syn::Ident,
    data: &syn::Ident,
) -> Result<(String, String)> {
    eq_derives(&s.attrs)?;
    ensure!(
        s.fields
            .iter()
            .all(|f| matches!(f.vis, syn::Visibility::Inherited) && f.attrs.iter().all(|a| a.path().is_ident("doc"))),
        "the underlying record must have private, unconditional fields"
    );
    let name = &s.ident;
    let (x, y) = extend(text, changes, name, &s.generics, owner, true)?;
    let visible = match s.vis {
        syn::Visibility::Public(_) => "pub ",
        syn::Visibility::Inherited => "",
        _ => bail!("unsupported record visibility"),
    };
    let a = s.generics.lt_token.context("missing record parameters")?.span.byte_range().start;
    let b = s.generics.gt_token.context("missing record parameters")?.span.byte_range().end;
    let params = text.get(a..b).context("invalid record parameters")?;
    let order = s.attrs.iter().find(|a| a.path().is_ident("derive")).map_or_else(
        || match &s.vis {
            syn::Visibility::Inherited => s.struct_token.span.byte_range().start,
            _ => s.vis.span().byte_range().start,
        },
        |a| a.span().byte_range().start,
    );
    let hidden = if visible.is_empty() { "" } else { "#[doc(hidden)] " };
    changes.add(
        order..order,
        format!(
            "{visible}type {name}{params} = {PREFIX}{name}<{x},{y},{MARK}<<{y} as {owner}<{x}>>::{data}>>; {hidden}"
        ),
    )?;
    Ok((x, y))
}

fn declare(text: &str, changes: &mut Changes, t: &ItemTrait, role: &Family, row: &syn::Ident) -> Result<String> {
    let data = member(t, role.data)?;
    let stack = member(t, role.stack)?;
    let generic = t.generics.type_params().next().context("missing trait parameter")?;
    let param = &generic.ident;
    ensure!(
        t.items.len() == 2
            && t.unsafety.is_none()
            && t.generics.params.len() == 1
            && generic.default.is_none()
            && t.generics.where_clause.is_none()
            && t.supertraits.len() == 1
            && fragment(text, &t.supertraits[0])? == "Sized",
        "expected a Sized trait with two associated types"
    );
    let p = fragment(text, generic)?;
    let bound = fragment(text, &data.bounds[0])?;
    ensure!(!p.contains("Self") && !bound.contains("Self"), "self-dependent projection bound");
    let dep = &data.ident;
    let evidence = format!("{PREFIX}Evidence");
    let end = t.supertraits[0].span().byte_range().end;
    changes.add(end..end, format!(" + {evidence}<{param},{MARK}<Self::{dep}>,Projected=Self::{dep}>"))?;
    changes.put(text, slot(stack, row, param)?, expanded(row, param, dep))?;
    Ok(format!(
        r#"
#[doc(hidden)]
pub trait {evidence}<{p}, {TAG}> {{
    type Projected: {bound};
}}
impl<{p}, {STORAGE}, {DATA}: {bound}> {evidence}<{param}, {MARK}<{DATA}>> for {STORAGE} {{
    type Projected = {DATA};
}}
"#
    ))
}

fn expanded(row: &syn::Ident, param: &syn::Ident, data: &syn::Ident) -> String {
    format!("{PREFIX}{row}<{param},Self,{MARK}<Self::{data}>>")
}

fn storage(
    text: &str,
    out: &mut Changes,
    file: &syn::File,
    offset: usize,
    trait_item: &ItemTrait,
    role: &Family,
    row: &syn::Ident,
) -> Result<()> {
    let (item, declaration) = file
        .items
        .iter()
        .find_map(|i| {
            let Item::Impl(item) = i else { return None };
            item.items.iter().find_map(|m| match m {
                syn::ImplItem::Type(t) if t.ident.span().byte_range().start == offset => Some((item, t)),
                _ => None,
            })
        })
        .context("missing local storage implementation")?;
    let (_, path, _) = item.trait_.as_ref().context("expected a trait impl")?;
    let args = arguments(path)?;
    ensure!(path.segments[0].ident == trait_item.ident && args.args.len() == 1, "different storage implementation");
    let syn::GenericArgument::Type(t) = &args.args[0] else { bail!("expected a generic storage implementation") };
    let p = plain(t)?;
    let ty = implementation_type(&declaration.ty, row)?;
    ensure!(pair(ty, row)? == (p.to_string(), "Self".into()), "unexpected recursive record in storage impl");
    out.put(text, ty, expanded(row, p, &member(trait_item, role.data)?.ident))
}

fn methods(
    text: &str,
    edits: &mut Changes,
    file: &syn::File,
    f: &Family,
    inner: &syn::Ident,
    owner: &syn::Ident,
) -> Result<()> {
    for (&at, kind) in &f.methods {
        let imp = file
            .items
            .iter()
            .find_map(|i| match i {
                Item::Impl(imp) if imp.impl_token.span.byte_range().start == at => Some(imp),
                _ => None,
            })
            .context("expected a local record impl")?;
        let role = imp.trait_.as_ref().and_then(|(_, t, _)| t.get_ident()).map(ToString::to_string);
        ensure!(
            role.as_deref().unwrap_or("inherent") == kind
                && imp.trait_.is_some() == (kind != "inherent")
                && imp.unsafety.is_none(),
            "unexpected record impl"
        );
        let (t, s) = extend(text, edits, inner, &imp.generics, owner, false)?;
        ensure!(pair(&imp.self_ty, inner)? == (t.clone(), s.clone()), "wrong impl parameter order");
        edits.put(text, &imp.self_ty, format!("{PREFIX}{inner}<{t},{s},{TAG}>"))?;
    }
    Ok(())
}

fn borrows(text: &str, changes: &mut Changes, file: &syn::File, f: &Family) -> Result<()> {
    for (&pos, (field_pos, _)) in &f.borrows {
        let s = record(file, pos)?;
        let field = field(s, *field_pos)?;
        let Type::Reference(r) = &field.ty else { bail!("expected a borrowed record") };
        let region = r.lifetime.as_ref().context("missing borrow lifetime")?;
        ensure!(
            r.mutability.is_some() && s.generics.lifetimes().any(|p| p.lifetime.ident == region.ident),
            "unexpected borrowed record lifetime"
        );
        let clause = s.generics.where_clause.as_ref().context("missing borrowed record bounds")?;
        let end = clause.where_token.span.byte_range().end;
        // This is exactly the well-formedness requirement of the
        // original field. Do not strengthen it to a bound on a reader.
        changes.add(end..end, format!(" {}: {},", fragment(text, &r.elem)?, fragment(text, region)?))?;
    }
    Ok(())
}

pub(super) fn rewrite(text: &str, f: &Family) -> Result<(String, Value)> {
    ensure!(!text.contains(PREFIX), "record cycle helper collision");
    let file = syn::parse_file(text)?;
    let t = file
        .items
        .iter()
        .find_map(|i| match i {
            Item::Trait(t) if t.ident.span().byte_range().start == f.owner => Some(t),
            _ => None,
        })
        .context("expected a module-level storage trait")?;
    let owner = &t.ident;
    let data = &member(t, f.data)?.ident;
    let row = record(&file, f.row)?;
    let inner = record(&file, f.inner)?;
    ensure!(
        matches!(inner.vis, syn::Visibility::Inherited)
            && inner.fields.len() == 1
            && [&t.ident, &row.ident, &inner.ident].iter().all(|id| !id.to_string().starts_with("r#")),
        "cannot expose an auxiliary record"
    );
    let mut changes = Changes::default();
    let helper = declare(text, &mut changes, t, f, &row.ident)?;
    let (x, y) = alias(text, &mut changes, row, owner, data)?;
    let q = &field(row, f.record_field)?.ty;
    ensure!(pair(q, &inner.ident)? == (x.clone(), y.clone()), "wrong nested storage parameters");
    changes.put(text, q, format!("{PREFIX}{}<{x},{y},{TAG}>", inner.ident))?;
    let (x, y) = alias(text, &mut changes, inner, owner, data)?;
    let q = projection(&field(inner, f.projection_field)?.ty, &y, data)?;
    changes.put(text, q, format!("<{y} as {PREFIX}Evidence<{x},{TAG}>>::Projected"))?;
    for &pos in f.storage.values() {
        storage(text, &mut changes, &file, pos, t, f, &row.ident)?;
    }
    methods(text, &mut changes, &file, f, &inner.ident, owner)?;
    borrows(text, &mut changes, &file, f)?;
    let (mut new, sites) = changes.finish(text)?;
    new.push_str(&helper);
    let report = json!({"owner":f.key,"projection":data.to_string(),"record":row.ident.to_string(),
        "inner":inner.ident.to_string(),"implementations":f.storage.len(),"outlives":f.borrows.len(),
        "helper_sha256":digest_bytes(helper.as_bytes()),"edits":sites});
    Ok((new, report))
}
