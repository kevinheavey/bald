//! A method contract applies to every implementation. Stock Rattle
//! cannot attach such a contract to a trait implemented by an unsized
//! type. The shared references that the method actually takes are
//! sized. Move just this operation and its verified identity projection
//! to the two sealed, borrowed receiver types, keeping both the default
//! and the explicit slice body.
use super::{Input, Route, calls};
use anyhow::{Context, Result, ensure};
use std::{fmt::Write, ops::Range};
use syn::{ImplItem, Item, Signature, TraitItem, Type, spanned::Spanned};

pub(super) const EXTENSION: &str = "__BaldBorrowedText";
const READ: &str = "__bald_text_bytes";
const SEAL: &str = "__bald_text_receivers";

#[derive(Debug, Eq, PartialEq, Clone)]
pub(super) struct Shape {
    pub module: String,
    length: String,
}

fn simple(id: &str) -> bool {
    !id.is_empty() && id.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}

// The rustc observations for the default have to agree with the
// selected explicit slice method. The identity row requires a sealed
// trait, no other receiver kinds and nothing but 'self' in the bodies.
pub(super) fn selected(
    input: &Input<'_>,
    tr: &syn::ItemTrait,
    raw: &syn::ImplItemFn,
    read: &syn::Ident,
    rows: &str,
    module: &str,
) -> Option<Shape> {
    let default = tr.items.iter().find_map(|i| match i {
        TraitItem::Fn(f) if f.sig.ident == raw.sig.ident => Some(f),
        _ => None,
    })?;
    let (target, view) = calls::conversion(default.default.as_ref()?)?;
    let project = tr.items.iter().find_map(|i| match i {
        TraitItem::Fn(f) if &f.sig.ident == read && f.default.is_none() => Some(f),
        _ => None,
    })?;
    if &view.method != read || !simple(module) || default.sig.unsafety.is_none() {
        return None;
    }
    let pos = |n| format!("{}:{n}", input.file.display());
    let at = pos(default.sig.ident.span().byte_range().start);
    let hits = rows
        .lines()
        .filter_map(|row| {
            let f = row.strip_prefix("byte_conversion\t")?.split('\t').collect::<Vec<_>>();
            (f.len() == 8 && f[1] == module && f[2] == at).then_some(f)
        })
        .collect::<Vec<_>>();
    if hits.len() != 2
        || !hits.iter().any(|f| f[0] == "cast" && f[3] == pos(target.span().byte_range().start) && f[6] == "core")
        || !hits.iter().any(|f| {
            f[0] == "identity"
                && f[3] == pos(view.method.span().byte_range().start)
                && f[4] == pos(project.sig.ident.span().byte_range().start)
        })
    {
        return None;
    }
    let mut array = None;
    for item in &input.ast.items {
        let Item::Impl(i) = item else { continue };
        if i.trait_.as_ref().is_none_or(|(_, t, _)| !t.is_ident(&tr.ident)) {
            continue;
        }
        let Type::Array(a) = &*i.self_ty else { continue };
        if i.items.iter().any(|j| matches!(j,ImplItem::Fn(f) if f.sig.ident==raw.sig.ident))
            || i.generics.params.len() != 1
            || i.generics.where_clause.is_some()
        {
            return None;
        }
        let syn::GenericParam::Const(n) = i.generics.params.first()? else { return None };
        let name = n.ident.to_string();
        if !matches!(&a.len,syn::Expr::Path(p) if p.path.is_ident(&n.ident))
            || !simple(&name)
            || array.replace(name).is_some()
        {
            return None;
        }
    }
    Some(Shape { module: module.to_owned(), length: array? })
}

fn edits(code: &str, range: Range<usize>, mut changes: Vec<(Range<usize>, String)>) -> Result<String> {
    let mut out = String::new();
    changes.sort_by_key(|(r, _)| (r.start, r.end));
    let mut next = range.start;
    for (r, text) in changes {
        out.push_str(code.get(next..r.start).context("conflicting borrowed conversion")?);
        out.push_str(&text);
        next = r.end;
    }
    out.push_str(code.get(next..range.end).context("invalid borrowed conversion")?);
    Ok(out)
}

struct Method {
    rust: String,
    dialect: String,
}

// The signature used to borrow Self. The new Self is that very
// borrow. Spell its lifetime in the return type. Retain the source
// attributes, body, unsafe qualifier and original cast target.
fn method(
    code: &str,
    span: Range<usize>,
    sig: &Signature,
    body: Option<&syn::Block>,
    declaration: bool,
) -> Result<Method> {
    let receiver = sig.receiver().context("expected text receiver")?;
    let syn::ReturnType::Type(_, result) = &sig.output else { anyhow::bail!("missing text result") };
    let Type::Reference(r) = &**result else { anyhow::bail!("expected a borrowed return") };
    ensure!(
        sig.inputs.len() == 1
            && sig.generics.params.is_empty()
            && sig.generics.where_clause.is_none()
            && sig.abi.is_none()
            && sig.constness.is_none()
            && sig.asyncness.is_none()
            && sig.variadic.is_none()
            && receiver.reference.as_ref().is_some_and(|(_, life)| life.is_none())
            && receiver.colon_token.is_none()
            && receiver.mutability.is_none()
            && receiver.attrs.is_empty()
            && r.lifetime.is_none()
            && r.mutability.is_none(),
        "unsupported borrowed conversion signature"
    );
    let life = r.and_token.span.byte_range().end;
    let mut change = vec![(receiver.span().byte_range(), "self".into()), (life..life, "'a ".into())];
    let claim = if sig.unsafety.is_some() {
        let (_, view) = calls::conversion(body.context("missing unsafe conversion")?).context("changed cast")?;
        change.push((view.method.span().byte_range(), READ.into()));
        " requires { IsUtf8 (octets self) } ensures { result.now ≡ octets self } "
    } else {
        change.push((sig.ident.span().byte_range(), READ.into()));
        " ensures { result.now ≡ octets self } "
    };
    let rust = edits(code, span.clone(), change.clone())?;
    if declaration {
        let at = body.map_or_else(|| sig.span().byte_range().end, |b| b.brace_token.span.open().byte_range().start);
        change.push((at..at, claim.to_owned()));
    }
    Ok(Method { rust, dialect: edits(code, span, change)? })
}

pub(super) struct Parts {
    pub base: String,
    pub extension: String,
    pub dialect: String,
}

impl Shape {
    pub fn split(&self, code: &str, route: &Route) -> Result<Parts> {
        ensure!([READ, SEAL, EXTENSION].iter().all(|n| !code.contains(n)), "reserved borrowed receiver name");
        let mut delete = vec![];
        let mut declaration = String::new();
        let mut slice = String::new();
        let mut array = String::new();
        let mut emitted = Vec::new();
        let mut seen = [0; 5];
        let mut declare = |pos: usize, target: &mut String, value: Method| {
            seen[pos] += 1;
            target.push_str(&value.rust);
            target.push('\n');
            emitted.push((pos, value));
        };
        for i in syn::parse_file(code)?.items {
            match i {
                Item::Trait(t) if t.ident == route.slice_trait => {
                    for m in t.items {
                        let TraitItem::Fn(f) = m else { continue };
                        let sig = &f.sig;
                        let span = f.span().byte_range();
                        if sig.ident == route.unchecked {
                            ensure!(sig.unsafety.is_some(), "missing unchecked method");
                            declare(0, &mut declaration, method(code, span.clone(), sig, f.default.as_ref(), true)?);
                            delete.push((span, String::new()));
                        } else if sig.ident == route.project {
                            ensure!(sig.unsafety.is_none() && f.default.is_none(), "expected a required view");
                            declare(1, &mut declaration, method(code, span, sig, None, true)?);
                        }
                    }
                }
                Item::Impl(i) if i.trait_.as_ref().is_some_and(|(_, tr, _)| tr.is_ident(&route.slice_trait)) => {
                    let is_slice = match &*i.self_ty {
                        Type::Slice(s) if matches!(&*s.elem,Type::Path(t) if t.path.is_ident("u8")) => true,
                        Type::Array(a)
                            if matches!(&*a.elem,Type::Path(t) if t.path.is_ident("u8"))
                                && matches!(&a.len,syn::Expr::Path(p) if p.path.is_ident(&self.length)) =>
                        {
                            false
                        }
                        _ => anyhow::bail!("unselected receiver for sealed borrowed conversion"),
                    };
                    for m in i.items {
                        let ImplItem::Fn(f) = m else { continue };
                        let sig = &f.sig;
                        let span = f.span().byte_range();
                        if sig.ident == route.unchecked {
                            ensure!(is_slice && sig.unsafety.is_some(), "changed unchecked implementation");
                            declare(2, &mut slice, method(code, span.clone(), sig, Some(&f.block), false)?);
                            delete.push((span, String::new()));
                        } else if sig.ident == route.project {
                            ensure!(
                                sig.unsafety.is_none()
                                    && matches!(f.block.stmts.as_slice(),[syn::Stmt::Expr(syn::Expr::Path(p), None)] if p.path.is_ident("self")),
                                "borrowed conversion is no longer an identity"
                            );
                            let m = method(code, span, sig, Some(&f.block), false)?;
                            if is_slice {
                                declare(3, &mut slice, m);
                            } else {
                                declare(4, &mut array, m);
                            }
                        }
                    }
                }
                _ => (),
            }
        }
        ensure!(seen == [1; 5], "incomplete borrowed extension {seen:?}");
        let base = edits(code, 0..code.len(), delete)?;
        let render = |contracts| {
            let n = &self.length;
            let mut out = format!(
                "\nmod {SEAL} {{\n    pub trait Closed {{}}\n    impl<'a> Closed for &'a [u8] {{}}\n    impl<'a, const {n}:usize> Closed for &'a [u8;{n}] {{}}\n}}\n\
                #[doc(hidden)]\npub trait {EXTENSION}<'a>: ::core::marker::Sized + {SEAL}::Closed {{\n"
            );
            if contracts {
                out.push_str("    ghost octets: { Self → List ℕ };\n");
                for (_, m) in emitted.iter().filter(|(i, _)| *i < 2) {
                    out.push_str(&m.dialect);
                    out.push('\n');
                }
            } else {
                out.push_str(&declaration);
            }
            let ghost = if contracts { "    ghost octets = { λ b. b.now };\n" } else { "" };
            out.push_str(&format!(
                "}}\nimpl<'a> {EXTENSION}<'a> for &'a [u8] {{\n{ghost}{slice}}}\n\
                 impl<'a,const {n}:usize> {EXTENSION}<'a> for &'a [u8;{n}] {{\n{ghost}{array}}}\n"
            ));
            out
        };
        Ok(Parts { base, extension: render(false), dialect: render(true) })
    }

    pub fn proof(&self, method: &str) -> Result<(String, String)> {
        let m = &self.module;
        let n = &self.length;
        let mut imports = String::new();
        let mut body = String::new();
        let mut claim = |name: String, bind: &str, rhs: &str| -> Result<()> {
            writeln!(imports, "from Rattle.@crate@.crate.needs use {name}-goal")?;
            writeln!(body, "pub {name} {{𝓁}} : {name}-goal {{𝓁}}\n{name} {bind} = {rhs}\n")?;
            Ok(())
        };
        // Impl paths use Rattle's type-name spelling, which strips
        // leading underscores. Trait and method names stay verbatim.
        let slice = format!("{m}-impl-{}-a-for-a-u8", EXTENSION.trim_start_matches('_'));
        for (prefix, bind) in [(format!("{m}-{EXTENSION}"), "_ k"), (slice.clone(), "k")] {
            claim(
                format!("{prefix}-{method}-from_utf8_unchecked-requires"),
                bind,
                &format!("subst IsUtf8 (sym k.{READ}.ensures.value) k.requires"),
            )?;
            claim(
                format!("{prefix}-{method}-returns"),
                bind,
                &format!("k.from_utf8_unchecked.ensures.value ∙ k.{READ}.ensures.value"),
            )?;
        }
        claim(format!("{slice}-{READ}-returns"), "k", "refl")?;
        claim(format!("{slice}-{n}-{READ}-returns"), "_ k", "refl")?;
        Ok((imports, body))
    }
}
