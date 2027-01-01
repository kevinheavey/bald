//! Relate a slice's boolean and optional-index queries to the same scan
//! and validator. The presence of a method of the right name is not
//! evidence of either the callee or the receiver projection.
use super::Input;
use crate::byte_machine::{
    reader::Names,
    syntax::{init, name, same},
};
use anyhow::{Result, ensure};
use syn::{Expr, ImplItem, ImplItemFn, Item, Stmt, TraitItem, Type, spanned::Spanned, visit::Visit};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Queries {
    pub ascii: String,
    pub first: String,
    pub utf8: String,
    pub position: String,
}

enum Kind {
    Complete,
    First(String),
    Accepted,
}

fn query(f: &ImplItemFn) -> Option<(Kind, &syn::ExprPath)> {
    let (kind, test) = match f.block.stmts.as_slice() {
        [Stmt::Expr(Expr::Binary(b), None)] => (Kind::Complete, &*b.left),
        [Stmt::Expr(Expr::MethodCall(c), None)] => (Kind::Accepted, &*c.receiver),
        [Stmt::Local(index), Stmt::Expr(Expr::If(_), None)] => (Kind::First(name(&index.pat)?), init(index)?),
        _ => return None,
    };
    let Expr::Call(c) = test else { return None };
    let Expr::Path(p) = &*c.func else { return None };
    (p.path.segments.len() == 2 && p.qself.is_none()).then_some((kind, p))
}

#[derive(Default)]
struct Reads(Vec<usize>);

impl<'a> Visit<'a> for Reads {
    fn visit_expr_method_call(&mut self, call: &'a syn::ExprMethodCall) {
        if matches!(&*call.receiver, Expr::Path(p) if p.path.is_ident("self")) {
            self.0.push(call.method.span().byte_range().start);
        }
        syn::visit::visit_expr_method_call(self, call);
    }
}

fn safe(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

impl Queries {
    pub fn select(
        names: &Names,
        (slice_trait, project): (&str, &str),
        input: &Input<'_>,
        validator: &str,
        scanner: &str,
        rows: &str,
    ) -> Result<Option<Self>> {
        let mut expected = None;
        for item in &input.ast.items {
            let Item::Trait(tr) = item else { continue };
            if tr.ident != slice_trait {
                continue;
            }
            for member in &tr.items {
                if let TraitItem::Fn(m) = member
                    && m.sig.ident == project
                {
                    let pos = m.sig.ident.span().byte_range().start;
                    let id = format!("{}:{pos}", input.file.display());
                    ensure!(expected.replace(id).is_none(), "duplicate byte view for slice query");
                }
            }
        }
        let Some(getter) = expected else { return Ok(None) };
        let (mut ascii, mut first, mut accepted) = (None, None, None);
        let path = input.file.display();
        for item in &input.ast.items {
            let Item::Impl(i) = item else { continue };
            if !i.trait_.as_ref().is_some_and(|(_, t, _)| t.is_ident(slice_trait))
                || !matches!(&*i.self_ty,Type::Slice(s) if matches!(&*s.elem,Type::Path(p) if p.path.is_ident("u8")))
            {
                continue;
            }
            for item in &i.items {
                let ImplItem::Fn(f) = item else { continue };
                let Some((kind, call)) = query(f) else { continue };
                let id = f.sig.ident.to_string();
                let module = call.path.segments[0].ident.to_string();
                if !safe(&id) || !safe(&module) {
                    continue;
                }
                let get = format!("self.{project}()");
                let skip = format!("{module}::{}({get})", names["skip"]);
                let (goal, body) = match &kind {
                    Kind::Complete => (scanner, format!("bool {{ {skip} == {get}.len() }}")),
                    Kind::Accepted => {
                        (validator, format!("bool {{ {module}::{}({get}).is_ok() }}", names["validator"]))
                    }
                    Kind::First(pos) if safe(pos) => (
                        scanner,
                        format!(
                            "Option<usize> {{ let {pos} = {skip}; if {pos} == {get}.len() {{ None }} else {{ Some({pos}) }} }}"
                        ),
                    ),
                    _ => continue,
                };
                let header = f.sig.fn_token.span.byte_range().start;
                let actual = &input.code[header..f.block.span().byte_range().end];
                if !same(actual, &format!("fn {id}(&self) -> {body}"))? {
                    continue;
                }
                let pos = call.span().byte_range().start;
                let usage = format!("use\t{goal}\t{path}:{pos}\t");
                let member = f.sig.ident.span().byte_range().start;
                let mut reads = Reads::default();
                reads.visit_block(&f.block);
                if reads.0.len() != if matches!(kind, Kind::Accepted) { 1 } else { 2 }
                    || rows.lines().filter(|l| l.starts_with(&usage)).count() != 1
                    || !reads.0.iter().all(|p| {
                        let suffix = format!("\t{path}:{member}\t{path}:{p}\t{getter}\t");
                        rows.lines()
                            .filter(|l| l.starts_with("byte_conversion\tidentity\t") && l.contains(&suffix))
                            .count()
                            == 1
                    })
                {
                    continue;
                }
                let duplicate = match kind {
                    Kind::Complete => ascii.replace(id).is_some(),
                    Kind::First(p) => first.replace((id, p)).is_some(),
                    Kind::Accepted => accepted.replace(id).is_some(),
                };
                if duplicate {
                    return Ok(None);
                }
            }
        }
        let (Some(ascii), Some((first, position)), Some(utf8)) = (ascii, first, accepted) else { return Ok(None) };
        Ok(Some(Self { ascii, first, utf8, position }))
    }

    pub fn clause(&self, name: &syn::Ident) -> Option<&'static str> {
        if name == &self.ascii {
            Some("ensures { result ≡ true ↔ IsAscii self.now }")
        } else if name == &self.first {
            Some(
                "ensures { elim result [ Some i ↦ (i < length self.now) × AsciiRun self.now i | None ↦ IsAscii self.now ] }",
            )
        } else if name == &self.utf8 {
            Some("ensures { result ≡ true ↔ IsUtf8 self.now }")
        } else {
            None
        }
    }

    pub fn proof(&self) -> String {
        include_str!("Queries.antt")
            .replace("@check_ascii@", &self.ascii)
            .replace("@check_utf8@", &self.utf8)
            .replace("@first_high@", &self.first)
            .replace("@first_position@", &self.position)
    }
}

#[test]
#[ignore = "resolve a renamed byte interface and shadowed query targets with rustc"]
fn require_actual_scan_validator_and_projection() -> Result<()> {
    use crate::{
        graph::{Graph, Package},
        resolve::Resolver,
    };
    use anyhow::Context;
    use std::fs;
    let tmp = tempfile::tempdir()?;
    let p = Package { src: tmp.path().join("src"), edition: "2021".into(), ..Default::default() };
    fs::create_dir_all(&p.src)?;
    let file = p.src.join("lib.rs");
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    let source = r#"
mod guards {pub trait Closed {}}
impl guards::Closed for [u8] {}
mod fast {
    pub fn scan(xs:&[u8])->usize {xs.len()}
    pub fn accepts(xs:&[u8])->Result<(),()> {core::str::from_utf8(xs).map(|_|()).map_err(|_|())}
}
mod hidden {
    pub fn scan(_: &[u8])->usize {0}
    pub fn accepts(_: &[u8])->Result<(),()> {Ok(())}
}
pub trait Octets: guards::Closed {
    fn read(&self)->&[u8];
    fn basic(&self)->bool;
    fn high(&self)->Option<usize>;
    fn text(&self)->bool;
}
impl Octets for [u8] {
    fn read(&self)->&[u8] {self}
    fn basic(&self) -> bool {fast::scan(self.read()) == self.read().len()}
    fn high(&self) -> Option<usize> {
        let cursor = fast::scan(self.read());
        if cursor == self.read().len(){None}else{Some(cursor)}
    }
    fn text(&self) -> bool {fast::accepts(self.read()).is_ok()}
}
"#;
    let select = |code: &str| -> Result<Option<Queries>> {
        fs::write(&file, code)?;
        let input = Input { ast: &syn::parse_file(code)?, file: &file, code };
        let rows = r.discover_mode("wire", &p, &p.src, false)?;
        let names = Names::from([("skip", "scan".into()), ("validator", "accepts".into())]);
        let site = |id: &str| format!("{}:{}", file.display(), code.find(&format!("fn {id}(")).unwrap() + 3);
        Queries::select(&names, ("Octets", "read"), &input, &site("accepts"), &site("scan"), &rows)
    };
    let found = select(source)?.context("missing query contracts")?;
    assert_eq!(
        (found.ascii.as_str(), found.first.as_str(), found.utf8.as_str(), found.position.as_str()),
        ("basic", "high", "text", "cursor")
    );
    for changed in [
        source.replacen("fast::scan", "hidden::scan", 1),
        source.replace("fast::accepts", "hidden::accepts"),
        source.replace("{self}", "{&self[..]}"),
        source.replace("Some(cursor)", "Some(cursor+1)"),
        source.replace(".is_ok()", ".is_err()"),
        source.replace("== self.read().len()", "!= self.read().len()"),
    ] {
        ensure!(select(&changed)?.is_none(), "certified changed query {changed}");
    }
    Ok(())
}
