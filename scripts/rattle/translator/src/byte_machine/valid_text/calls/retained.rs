//! Tie the actual Result::Err construction to the vector move selected
//! in the unsafe branch. Recover accessors only for that exact struct.
//! A similar getter on another local error carries no evidence here.
use super::{Call, Input, id, method_call, name, only, pos, tail};
use syn::{Expr, ImplItem, Item, Member, Pat, TraitItemFn, Type, spanned::Spanned};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Retained {
    pub error: String,
    pub bytes: String,
    pub detail: String,
    pub getter: String,
    pub take: String,
    pub reason: String,
    pub first: bool,
    pub scope: String,
}

struct Observation<'a> {
    kind: &'a str,
    member: &'a str,
    expr: &'a str,
    fields: [&'a str; 4],
}

fn observations(text: &str) -> Option<Vec<Observation<'_>>> {
    text.lines()
        .filter_map(|l| l.strip_prefix("byte_retained\t"))
        .map(|record| {
            let cells = record.split('\t').collect::<Vec<_>>();
            let [kind, member, expr, ty, bytes, detail, reason] = cells.as_slice() else { return None };
            Some(Observation { kind, member, expr, fields: [ty, bytes, detail, reason] })
        })
        .collect()
}

fn checked_arm(f: &TraitItemFn, at: usize, error: &str, bytes: &str, detail: &str) -> Option<(bool, usize)> {
    let Expr::Match(m) = tail(f.default.as_ref()?)? else { return None };
    if m.arms.len() != 2 || m.arms.iter().any(|a| a.guard.is_some()) {
        return None;
    }
    only(m.arms.iter().enumerate().filter_map(|(idx, arm)| {
        let Pat::TupleStruct(pat) = &arm.pat else { return None };
        let Pat::Ident(binding) = pat.elems.first()? else { return None };
        let Expr::Call(e) = &*arm.body else { return None };
        let Expr::Struct(s) = e.args.first()? else { return None };
        if pat.elems.len() != 1
            || binding.subpat.is_some()
            || e.args.len() != 1
            || !e.attrs.is_empty()
            || s.span().byte_range().start != at
            || !s.path.is_ident(error)
            || s.rest.is_some()
            || s.fields.len() != 2
        {
            return None;
        }
        let field = |key: &str| {
            only(s.fields.iter().filter_map(|f| {
                let Member::Named(i) = &f.member else { return None };
                (i == key).then_some(&f.expr)
            }))
        };
        let Expr::Path(reason) = field(detail)? else { return None };
        if !reason.path.is_ident(&binding.ident) {
            return None;
        }
        Some((idx == 0, id(&method_call(field(bytes)?)?.method)))
    }))
}

fn accessor(input: &Input<'_>, row: &Observation<'_>, owner: &str, field: &str, by_ref: bool) -> Option<String> {
    let start = pos(input.file, row.member)?;
    let m = only(input.ast.items.iter().filter_map(|item| {
        let Item::Impl(i) = item else { return None };
        if i.trait_.is_some() || !matches!(&*i.self_ty,Type::Path(t) if t.path.is_ident(owner)) {
            return None;
        }
        only(i.items.iter().filter_map(|entry| match entry {
            ImplItem::Fn(f) if id(&f.sig.ident) == start => Some(f),
            _ => None,
        }))
    }))?;
    let recv = m.sig.receiver()?;
    let method = m.sig.ident.to_string();
    if recv.reference.is_some() != by_ref
        || recv.mutability.is_some()
        || recv.colon_token.is_some()
        || m.sig.inputs.len() != 1
        || !name(&method)
    {
        return None;
    }
    let mut expr = tail(&m.block)?;
    if by_ref {
        let Expr::Reference(r) = expr else { return None };
        if r.mutability.is_some() {
            return None;
        }
        expr = &r.expr;
    }
    let Expr::Field(f) = expr else { return None };
    if !matches!(&*f.base,Expr::Path(p) if p.path.is_ident("self"))
        || !matches!(&f.member,Member::Named(i) if i==field)
        || pos(input.file, row.expr)? != f.span().byte_range().start
    {
        return None;
    }
    Some(method)
}

pub(super) fn select(
    input: &Input<'_>,
    records: &str,
    checked: &TraitItemFn,
    take: &Call<'_>,
    calls: &[&Call<'_>],
    prefix: &str,
) -> Option<Retained> {
    let all = observations(records)?;
    let row = only(
        all.iter().filter(|r| r.kind == "construct" && pos(input.file, r.member) == Some(id(&checked.sig.ident))),
    )?;
    let [ty, b, d, _] = row.fields;
    let def = only(input.ast.items.iter().filter_map(|i| match i {
        Item::Struct(s) if id(&s.ident) == pos(input.file, ty)? => Some(s),
        _ => None,
    }))?;
    let field = |loc: &str| {
        only(def.fields.iter().filter_map(|f| {
            let ident = f.ident.as_ref()?;
            (id(ident) == pos(input.file, loc)?).then(|| ident.to_string())
        }))
    };
    let error = def.ident.to_string();
    let bytes = field(b)?;
    let detail = field(d)?;
    if ![&error, &bytes, &detail].iter().all(|s| name(s)) {
        return None;
    }
    let (first, site) = checked_arm(checked, pos(input.file, row.expr)?, &error, &bytes, &detail)?;
    let recovered = only(calls.iter().filter(|c| c.member == row.member && c.kind == "move"))?;
    if recovered.target != take.target || recovered.peer != take.peer || pos(input.file, recovered.site)? != site {
        return None;
    }
    let read = |kind: &str, field: &str, borrowed| {
        accessor(input, only(all.iter().filter(|r| r.kind == kind && r.fields == row.fields))?, &error, field, borrowed)
    };
    let getter = read("borrow", &bytes, true)?;
    let take = read("recover", &bytes, false)?;
    let reason = read("reason", &detail, true)?;
    let scope = format!("{prefix}impl-{error}");
    Some(Retained { error, bytes, detail, getter, take, reason, first, scope })
}

#[cfg(test)]
mod tests {
    use super::super::rows;
    use super::*;
    use crate::{
        graph::{Graph, Package},
        resolve::Resolver,
    };
    use anyhow::{Context, Result};
    use std::fs;

    const SOURCE: &str = r#"
mod internal { pub trait Seal {} }
impl internal::Seal for Vec<u8> {}
pub struct Fault { pub index:usize }
pub struct Lost { why: Fault, storage: Vec<u8> }
impl Lost {
    pub fn recycle(self)->Vec<u8> { self.storage }
    pub fn details(&self)->&Fault { &self.why }
    pub fn get(&self)->&[u8] { &self.storage }
}
fn valid(input:&[u8])->Result<(),Fault>{
    core::str::from_utf8(input).map(|_|()).map_err(|e|Fault{index:e.valid_up_to()})
}
pub trait Packet: internal::Seal+Sized {
    fn steal(self)->Vec<u8>;
    fn view(&self)->&Vec<u8>;
    unsafe fn unchecked(self)->String { String::from_utf8_unchecked(self.steal()) }
    fn convert(self)->Result<String,Lost>{
        match valid(self.view()){
            Ok(())=>Ok(unsafe{self.unchecked()}),
            Err(why)=>Err(Lost{why,storage:self.steal()}),
        }
    }
}
impl Packet for Vec<u8> {
    fn steal(self)->Vec<u8>{self}
    fn view(&self)->&Vec<u8>{self}
}
"#;

    fn extract(text: &str) -> Result<Option<Retained>> {
        let tmp = tempfile::tempdir()?;
        let p = Package { src: tmp.path().join("src"), edition: "2021".into(), ..Default::default() };
        fs::create_dir(&p.src)?;
        let file = p.src.join("lib.rs");
        fs::write(&file, text)?;
        let g = Graph::new();
        let r = Resolver::new(&g)?;
        let ast = syn::parse_file(text)?;
        let input = Input { file: &file, ast: &ast, code: text };
        let checked = ast
            .items
            .iter()
            .find_map(|item| {
                let Item::Trait(t) = item else { return None };
                t.items.iter().find_map(|m| match m {
                    syn::TraitItem::Fn(f) if f.sig.ident == "convert" => Some(f),
                    _ => None,
                })
            })
            .context("missing test conversion")?;
        let records = r.discover("packets", &p, &p.src)?;
        let calls = rows(&records)?;
        let cast = only(calls.iter().filter(|r| r.kind == "cast")).context("missing owned cast")?;
        let take =
            only(calls.iter().filter(|r| r.member == cast.member && r.kind == "move")).context("missing move")?;
        Ok(select(&input, &records, checked, take, &calls.iter().collect::<Vec<_>>(), ""))
    }

    #[test]
    fn resolve_error_and_payload_in_reverse_arm_order() -> Result<()> {
        let t = extract(SOURCE)?.context("missing renamed recovery")?;
        assert!(!t.first);
        assert_eq!((&*t.scope, &*t.bytes, &*t.detail), ("impl-Lost", "storage", "why"));
        assert_eq!((&*t.getter, &*t.take, &*t.reason), ("get", "recycle", "details"));
        assert!(observations("byte_retained\tconstruct\tincomplete\n").is_none());
        Ok(())
    }

    #[test]
    fn unrelated_constructor_subslice_copy_and_discard_have_no_certificate() -> Result<()> {
        let factory =
            SOURCE.replace("=>Err(Lost", "=>report(Lost") + "\nfn report(x:Lost)->Result<String,Lost>{Err(x)}\n";
        for text in [
            factory,
            SOURCE.replace("{ &self.storage }", "{ &self.storage[..] }"),
            SOURCE.replace("{ self.storage }", "{ self.storage.clone() }"),
            SOURCE.replace("storage:self.steal()", "storage:Vec::new()"),
        ] {
            assert!(extract(&text)?.is_none(), "{text}")
        }
        Ok(())
    }
}
