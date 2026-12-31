//! Generate checked proofs for iterator methods that remain overrides.
//! The default iterator step relation says nothing about the elements.
//! A nonzero count still requires an inhabitant of the result's item
//! type. Replay the actual branch's tally with its item injection.
use super::*;
use std::fmt::Write;
use syn::{Expr, ImplItem, ImplItemFn, Item, ItemImpl, Stmt, Type};

fn expr(f: &ImplItemFn) -> Option<&Expr> {
    let [Stmt::Expr(e, None)] = f.block.stmts.as_slice() else { return None };
    Some(e)
}
fn method<'a>(imp: &'a ItemImpl, name: &str) -> Option<&'a ImplItemFn> {
    imp.items.iter().find_map(|item| match item {
        ImplItem::Fn(f) if f.sig.ident == name => Some(f),
        _ => None,
    })
}
fn macro_name(e: &Expr) -> Option<String> {
    let Expr::Macro(m) = e else { return None };
    Some(m.mac.path.segments.last()?.ident.to_string())
}
fn ty(imp: &ItemImpl) -> Option<String> {
    let Type::Path(p) = &*imp.self_ty else { return None };
    Some(p.path.segments.last()?.ident.to_string())
}
fn trait_name(imp: &ItemImpl) -> Option<String> {
    Some(imp.trait_.as_ref()?.1.segments.last()?.ident.to_string())
}
fn start(out: &mut String, name: &str) {
    writeln!(out, "\npub {name} {{𝓁}} : needs.{name}-goal {{𝓁}}\n{name} g it =").unwrap();
}

#[derive(Default)]
struct Answers {
    types: BTreeSet<String>,
    code: String,
}

impl Answers {
    fn traversal(&mut self, module: &str, imp: &ItemImpl, source: &[Item], expanded: &[Item]) -> Option<()> {
        let owner = ty(imp)?;
        let params = imp.generics.type_params().map(|p| p.ident.to_string()).collect::<Vec<_>>();
        let [left, right] = params.as_slice() else { return None };
        let count = method(imp, "count")?;
        let prefix = macro_name(expr(count)?)?;
        let mut candidates = expanded.iter().filter_map(|item| match item {
            Item::Impl(i) if ty(i).as_ref() == Some(&owner) && trait_name(i).as_deref() == Some("Iterator") => Some(i),
            _ => None,
        });
        let i = candidates.next()?;
        if candidates.next().is_some() {
            return None;
        }
        let Expr::Match(m) = expr(method(i, "count")?)? else { return None };
        let field = match &*m.expr {
            Expr::Path(e) if e.path.is_ident("self") => "self".to_owned(),
            Expr::Field(e) if matches!(&*e.base,Expr::Path(p) if p.path.is_ident("self")) => {
                let syn::Member::Named(n) = &e.member else { return None };
                n.to_string()
            }
            _ => return None,
        };
        let [a, b] = m.arms.as_slice() else { return None };
        let branch = |arm: &syn::Arm| -> Option<String> {
            let syn::Pat::TupleStruct(p) = &arm.pat else { return None };
            let Expr::MethodCall(call) = &*arm.body else { return None };
            if call.method != "count" || !call.args.is_empty() || arm.guard.is_some() {
                return None;
            }
            Some(p.path.segments.last()?.ident.to_string())
        };
        let variants = [branch(a)?, branch(b)?];
        let output = i.items.iter().find_map(|x| match x {
            ImplItem::Type(t) if t.ident == "Item" => Some(&t.ty),
            _ => None,
        })?;
        let Type::Path(item) = output else { return None };
        let tag = item.path.segments.last()?;
        let tagged = matches!(&tag.arguments,syn::PathArguments::AngleBracketed(args) if args.args.len()==2);
        if !tagged && tag.ident != "Item" {
            return None;
        }
        let base = |t: &str| format!("{module}impl-{t}-for-{owner}-{left}-{right}");
        start(&mut self.code, &format!("{}-count-returns", base("Iterator")));
        writeln!(self.code, "    elim it.{prefix}!match-{field}.branch [").unwrap();
        for (side, v) in ["inl", "inr"].into_iter().zip(&variants) {
            let inject = if tagged { v.as_str() } else { "(λ x. x)" };
            writeln!(self.code,"      | {side} h ↦ rw h.value-is (forwarded _ {inject} it.args.self h.{prefix}!count-in-{v}.ensures.value)").unwrap();
        }
        self.code.push_str("    ]\n");
        if tagged {
            self.types.insert(tag.ident.to_string());
            self.types.extend(variants);
        }
        for op in ["last", "nth", "nth_back"] {
            let kind = if op == "nth_back" { "DoubleEndedIterator" } else { "Iterator" };
            let decl = expanded.iter().any(|item| {
                matches!(item,Item::Impl(i) if ty(i).as_ref()==Some(&owner) &&
                trait_name(i).as_deref()==Some(kind)&&method(i,op).is_some())
            });
            if !decl {
                continue;
            }
            let name = format!("{}-{op}", base(kind));
            if !tagged {
                start(&mut self.code, &format!("{name}-returns"));
                self.code.push_str(if op == "last" { "    lasts_anyhow _ _\n" } else { "    skips_anyhow _ _ _ _\n" });
                continue;
            }
            let mut candidates = source.iter().filter_map(|item| match item {
                Item::Impl(i) if ty(i).as_ref() == Some(&owner) && trait_name(i).as_deref() == Some(kind) => {
                    method(i, op)
                }
                _ => None,
            });
            let f = candidates.next()?;
            if candidates.next().is_some() {
                return None;
            }
            let index = if op == "last" {
                None
            } else {
                let syn::FnArg::Typed(arg) = f.sig.inputs.get(1)? else { return None };
                let syn::Pat::Ident(n) = &*arg.pat else { return None };
                Some(&n.ident)
            };
            let Some(Expr::Call(call)) = expr(f) else { continue };
            let Some(wrap) = call.args.first().and_then(macro_name) else { continue };
            let none = format!("(let x : Option ({} g.{left}-Item.Value g.{right}-Item.Value) = none in x)", tag.ident);
            let some = format!("(some it.{wrap}!match-{field}.value)");
            for (goal, v) in [
                (format!("{wrap}!returns-in_err-{op}"), &none),
                (format!("{wrap}!returns-in_err-{op}-2"), &none),
                ("returns".into(), &some),
            ] {
                start(&mut self.code, &format!("{name}-{goal}"));
                if let Some(index) = index {
                    writeln!(self.code, "    skips_anyhow it.args.self.old it.args.{index} {v} it.args.self.new")
                        .unwrap();
                } else {
                    writeln!(self.code, "    lasts_anyhow it.args.self {v}").unwrap();
                }
            }
        }
        Some(())
    }
}

pub(super) fn derive(src: &Path, id: &str, expanded: &syn::File, plan: &Plan) -> Result<Option<String>> {
    let mut answers = Answers::default();
    for (path, sites) in &plan.files {
        if !sites.declarations.values().any(|(t, _)| t == "Iterator") {
            continue;
        }
        let module = path.strip_prefix(src)?.with_extension("");
        let mut scope = &expanded.items;
        let mut prefix = String::new();
        for component in module.iter().filter(|c| *c != "lib" && *c != "mod") {
            let name = component.to_str().context("invalid module path")?;
            let Some(inner) = scope.iter().find_map(|item| match item {
                Item::Mod(m) if m.ident == name => m.content.as_ref().map(|c| &c.1),
                _ => None,
            }) else {
                return Ok(None);
            };
            scope = inner;
            prefix.push_str(name);
            prefix.push('-');
        }
        let source = syn::parse_file(&fs::read_to_string(path)?)?;
        for item in &source.items {
            if let Item::Impl(i) = item
                && trait_name(i).as_deref() == Some("Iterator")
            {
                answers.traversal(&prefix, i, &source.items, scope);
            }
        }
    }
    if answers.code.is_empty() {
        return Ok(None);
    }
    let types = answers.types.into_iter().collect::<Vec<_>>().join(", ");
    let mut header = include_str!("IteratorForward.antt.in").to_owned();
    if types.is_empty() {
        header = header.replace("from Rattle.@crate@.types use @types@\n", "");
    }
    Ok(Some(header.replace("@crate@", id).replace("@types@", &types) + &answers.code))
}
