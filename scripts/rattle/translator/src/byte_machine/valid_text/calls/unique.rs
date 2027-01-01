//! Contracts for a reborrow of the entire receiver and edits that
//! delegate once to an inherent Vec operation. Match both sides of the
//! call. An identity projection alone says nothing about its caller.
use super::{Input, id, implementation, method, method_call, name, only, pos, tail};
use syn::{Expr, FnArg, Item, ItemTrait, Pat, Signature, Stmt, spanned::Spanned};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::byte_machine) struct Edits {
    pub slice: String,
    pub vector: String,
    pub push: String,
    pub argument: String,
    pub pop: String,
}

struct Evidence<'a> {
    op: &'a str,
    tr: &'a str,
    slot: &'a str,
    member: &'a str,
    site: &'a str,
}

fn records(text: &str) -> Option<Vec<Evidence<'_>>> {
    text.lines()
        .filter_map(|s| s.strip_prefix("byte_unique\t"))
        .map(|s| {
            let parts = s.split('\t').collect::<Vec<_>>();
            let [op @ ("slice" | "vector" | "push" | "pop"), tr, slot, member, site] = parts.as_slice() else {
                return None;
            };
            Some(Evidence { op, tr, slot, member, site })
        })
        .collect()
}

fn ordinary(s: &Signature, arity: usize) -> bool {
    name(&s.ident.to_string())
        && s.unsafety.is_none()
        && s.generics.params.is_empty()
        && s.inputs.len() == arity
        && s.receiver().is_some_and(|r| r.reference.is_some() && r.mutability.is_some() && r.colon_token.is_none())
}

fn projection<'a, 'b>(
    input: &Input<'a>,
    tr: &str,
    op: &str,
    rows: &'b [Evidence<'b>],
) -> Option<(&'a ItemTrait, &'b Evidence<'b>, String)> {
    let t = only(input.ast.items.iter().filter_map(|i| match i {
        Item::Trait(t) if t.ident == tr => Some(t),
        _ => None,
    }))?;
    let row = only(rows.iter().filter(|r| r.op == op && pos(input.file, r.tr) == Some(id(&t.ident))))?;
    let def = method(t, pos(input.file, row.slot)?)?;
    let view = def.sig.ident.to_string();
    let body = only(input.ast.items.iter().filter_map(|item| {
        let Item::Impl(i) = item else { return None };
        if !i.trait_.as_ref()?.1.is_ident(tr) {
            return None;
        }
        let f = implementation(i, &view)?;
        (id(&f.sig.ident) == pos(input.file, row.member)?).then_some(f)
    }))?;
    let Expr::Path(ret) = tail(&body.block)? else { return None };
    (def.default.is_none()
        && ordinary(&def.sig, 1)
        && ordinary(&body.sig, 1)
        && ret.path.is_ident("self")
        && ret.span().byte_range().start == pos(input.file, row.site)?)
    .then_some((t, row, view))
}

impl Edits {
    pub(super) fn select(input: [&Input<'_>; 2], traits: (&str, &str), text: &str) -> Option<Self> {
        let rows = records(text)?;
        let (_, _, slice) = projection(input[0], traits.0, "slice", &rows)?;
        let (tr, read, vector) = projection(input[1], traits.1, "vector", &rows)?;
        let file = input[1].file;
        let edit = |op: &str, count: usize| {
            let row = only(rows.iter().filter(|r| r.op == op && r.tr == read.tr && r.slot == read.slot))?;
            let f = method(tr, pos(file, row.member)?)?;
            let [Stmt::Expr(Expr::MethodCall(call), semi)] = f.default.as_ref()?.stmts.as_slice() else {
                return None;
            };
            if !ordinary(&f.sig, count + 1)
                || call.args.len() != count
                || call.method != op
                || call.turbofish.is_some()
                || id(&call.method) != pos(file, row.site)?
                || method_call(&call.receiver)?.method != vector
                || (op == "pop" && semi.is_some())
            {
                return None;
            }
            Some((f, call))
        };
        let (append, invocation) = edit("push", 1)?;
        let FnArg::Typed(value) = &append.sig.inputs[1] else { return None };
        let Pat::Ident(binding) = &*value.pat else { return None };
        let argument = binding.ident.to_string();
        if !name(&argument)
            || binding.by_ref.is_some()
            || binding.subpat.is_some()
            || !matches!(&invocation.args[0],Expr::Path(p) if p.path.is_ident(&binding.ident))
        {
            return None;
        }
        let push = append.sig.ident.to_string();
        let pop = edit("pop", 0)?.0.sig.ident.to_string();
        Some(Self { slice, vector, push, argument, pop })
    }
}

#[test]
fn reject_incomplete_projection_records() {
    assert!(records("byte_unique\tpush\ta\tb\tc\ncomplete\n").is_none());
    assert!(records("byte_unique\tclone\ta\tb\tc\td\ncomplete\n").is_none());
}

#[test]
#[ignore = "prove the selection depends on the actual Vec and mutable self identity with rustc"]
fn identify_renamed_edits() -> anyhow::Result<()> {
    use crate::{
        graph::{Graph, Package},
        resolve::Resolver,
    };
    use anyhow::{Context, ensure};
    use std::fs;
    let tmp = tempfile::tempdir()?;
    let p = Package { src: tmp.path().join("src"), edition: "2021".into(), ..Default::default() };
    fs::create_dir_all(&p.src)?;
    let file = p.src.join("lib.rs");
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    let source = r#"
pub trait Source { fn edit(&mut self)->&mut [u8]; }
impl Source for [u8] { fn edit(&mut self)->&mut [u8]{self} }
pub trait Sink {
    fn storage(&mut self)->&mut Vec<u8>;
    fn append_one(&mut self, x:u8) { self.storage().push(x); }
    fn remove_one(&mut self)->Option<u8> { self.storage().pop() }
}
impl Sink for Vec<u8> { fn storage(&mut self)->&mut Vec<u8>{self} }
"#;
    let select = |text: &str| -> anyhow::Result<Option<Edits>> {
        fs::write(&file, text)?;
        let input = Input { ast: &syn::parse_file(text)?, file: &file, code: text };
        let rows = r.discover_mode("records", &p, &p.src, false)?;
        Ok(Edits::select([&input, &input], ("Source", "Sink"), &rows))
    };
    let actual = select(source)?.context("no mutable views")?;
    assert_eq!(
        (
            actual.slice.as_str(),
            actual.vector.as_str(),
            actual.push.as_str(),
            actual.argument.as_str(),
            actual.pop.as_str()
        ),
        ("edit", "storage", "append_one", "x", "remove_one")
    );
    for code in [
        source.replacen("{self}", "{&mut self[1..]}", 1),
        source.replace("Vec<u8>{self}", "Vec<u8>{self.clear();self}"),
        source.replace("push(x)", "push(x ^ 1)"),
        source.replace("push(x)", "push(x); self.storage().reverse()"),
        source.replace(".pop()", ".pop().map(|_|0)"),
        format!(
            r#"pub struct Vec<T>(std::vec::Vec<T>);
            impl Vec<u8> {{
                fn push(&mut self,x:u8) {{ self.0.push(!x); }}
                fn pop(&mut self)->Option<u8> {{ self.0.pop() }}
            }}
            {source}"#
        ),
    ] {
        ensure!(select(&code)?.is_none(), "accepted non-identity storage or changed edits {code}");
    }
    Ok(())
}
