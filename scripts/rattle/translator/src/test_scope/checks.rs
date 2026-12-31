//! Expand a test-only primitive type check using its locked Cargo inputs.
//! Identify the operation from the compiler, never the name of a macro.
//! No test dependency becomes a regular dependency of the output.
use super::{Package, Resolver, ident};
use crate::{expansion::tokens, reports::digest_bytes};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{collections::BTreeMap, fs, ops::Range, path::Path};
use syn::{Expr, Item, Stmt, Token, spanned::Spanned};

#[cfg(test)]
mod tests;

struct Call {
    range: Range<usize>,
    site: String,
    provider: String,
    operands: [String; 2],
    left: String,
    right: String,
}

fn path(path: &syn::Path) -> Option<String> {
    if path.leading_colon.is_some() || path.segments.iter().any(|s| !s.arguments.is_none()) {
        return None;
    }
    Some(path.segments.iter().map(|s| s.ident.to_string()).collect::<Vec<_>>().join("::"))
}

fn candidate(file: &Path, p: &Package, m: &syn::ItemMacro) -> Option<Call> {
    if !m.attrs.is_empty() || m.ident.is_some() || m.semi_token.is_none() {
        return None;
    }
    let dev = |x: &str| p.dev_names.contains(x) && !p.deps.iter().any(|name| ident(name) == x);
    let name = path(&m.mac.path)?;
    let (provider, _) = name.split_once("::")?;
    if !dev(provider) {
        return None;
    }
    let args = m.mac.parse_body_with(syn::punctuated::Punctuated::<syn::Path, Token![,]>::parse_terminated).ok()?;
    if args.len() != 2 {
        return None;
    }
    let left = path(&args[0])?;
    let right = path(&args[1])?;
    if !dev(right.split_once("::")?.0) || dev(left.split("::").next()?) {
        return None;
    }
    let span = m.mac.span().byte_range();
    let site = format!("{}:{}\t{}:{}", file.display(), span.start, file.display(), span.end);
    let operands = [0, 1].map(|i| format!("{}:{}", file.display(), args[i].span().byte_range().start));
    Some(Call { range: m.span().byte_range(), site, provider: provider.into(), operands, left, right })
}

fn calls(file: &Path, p: &Package, source: &str) -> Vec<Call> {
    let Ok(body) = syn::parse_file(source) else { return vec![] };
    let mut found = vec![];
    for item in body.items {
        let Item::Mod(module) = item else { continue };
        let [attr] = &module.attrs[..] else { continue };
        if !attr.path().is_ident("cfg") || !attr.parse_args::<syn::Ident>().is_ok_and(|id| id == "test") {
            continue;
        }
        let Some((_, items)) = module.content else { continue };
        for item in items {
            if let Item::Macro(m) = item
                && let Some(c) = candidate(file, p, &m)
            {
                found.push(c);
            }
        }
    }
    found
}

#[derive(Default)]
struct Facts {
    expansion: Option<String>,
    typed: Option<(String, String, String)>,
    rejected: bool,
}

fn collect(rows: &str, calls: &[Call]) -> Result<BTreeMap<String, Facts>> {
    let requested = calls.iter().map(|c| (c.site.as_str(), c)).collect::<BTreeMap<_, _>>();
    let mut data = BTreeMap::<String, Facts>::new();
    for row in rows.lines() {
        let fields = row.split('\t').collect::<Vec<_>>();
        let [action, start, end, rest @ ..] = fields.as_slice() else { anyhow::bail!("invalid test check evidence") };
        let site = format!("{start}\t{end}");
        let Some(call) = requested.get(site.as_str()) else { continue };
        let facts = data.entry(site).or_default();
        match (*action, rest) {
            ("item", [origin, text]) if *origin == call.provider && facts.expansion.is_none() => {
                facts.expansion = Some(serde_json::from_str(text)?);
            }
            ("typed", [origin, op, x, y, external, a, b])
                if *origin == call.provider
                    && facts.typed.is_none()
                    && call.right.split_once("::").is_some_and(|(name, _)| name == *external)
                    && *a == call.operands[0]
                    && *b == call.operands[1] =>
            {
                facts.typed = Some(((*op).into(), (*x).into(), (*y).into()));
            }
            _ => facts.rejected = true,
        }
    }
    Ok(data)
}

// Accept a whole const, with no extra attributes, statements or output.
// Preserve the local equality test, including the associated-type bound.
// The only change to that expansion is the spelling of the second type.
fn equality(text: &str, call: &Call, primitive: &str) -> Result<Option<String>> {
    let c: syn::ItemConst = syn::parse_str(text)?;
    let Expr::Closure(closure) = &*c.expr else { return Ok(None) };
    let Expr::Block(outer) = &*closure.body else { return Ok(None) };
    let [Stmt::Expr(Expr::Block(inner), None)] = &outer.block.stmts[..] else { return Ok(None) };
    let [
        Stmt::Item(Item::Trait(tr)),
        Stmt::Item(Item::Impl(imp)),
        Stmt::Item(Item::Fn(f)),
        Stmt::Expr(Expr::Call(invoke), Some(_)),
    ] = &inner.block.stmts[..]
    else {
        return Ok(None);
    };
    let [syn::TraitItem::Type(assoc)] = &tr.items[..] else { return Ok(None) };
    let (Some(u), Some(a), Some(b)) =
        (imp.generics.type_params().next(), f.sig.generics.type_params().next(), f.sig.generics.type_params().nth(1))
    else {
        return Ok(None);
    };
    let (tr, assoc, func, u, a, b) = (&tr.ident, &assoc.ident, &f.sig.ident, &u.ident, &a.ident, &b.ident);
    let (left, right) = (&call.left, &call.right);
    let expected = format!(
        "const _: fn() = || {{ {{
        trait {tr} {{ type {assoc}: ?Sized; }}
        impl<{u}: ?Sized> {tr} for {u} {{ type {assoc} = Self; }}
        fn {func}<{a}, {b}>() where {a}: ?Sized + {tr}<{assoc} = {b}>, {b}: ?Sized {{}}
        {func}::<{left}, {right}>();
    }} }};"
    );
    if tokens(text)? != tokens(&expected)? {
        return Ok(None);
    }
    let Expr::Path(path) = &*invoke.func else { return Ok(None) };
    let args = &path.path.segments.last().context("no assertion call")?.arguments;
    let syn::PathArguments::AngleBracketed(args) = args else { return Ok(None) };
    let mut code = text.to_owned();
    code.replace_range(args.args[1].span().byte_range(), primitive);
    Ok(Some(code.split_whitespace().collect::<Vec<_>>().join(" ")))
}

// In Rust even naming transmute::<X,Y> checks equal sizes. Rattle MIR
// accepts that expression for different sizes. Emit an actual constant
// comparison only after rustc confirms the intrinsic and both operands.
fn size(text: &str, call: &Call, primitive: &str) -> Result<Option<String>> {
    let c: syn::ItemConst = syn::parse_str(text)?;
    let Expr::Closure(closure) = &*c.expr else { return Ok(None) };
    let Expr::Block(body) = &*closure.body else { return Ok(None) };
    let [Stmt::Local(binding)] = &body.block.stmts[..] else { return Ok(None) };
    let Some(init) = &binding.init else { return Ok(None) };
    let Expr::Path(expr) = &*init.expr else { return Ok(None) };
    let Some(last) = expr.path.segments.last() else { return Ok(None) };
    let end = last.ident.span().byte_range().end;
    let name = &text[expr.path.span().byte_range().start..end];
    let (left, right) = (&call.left, &call.right);
    if tokens(text)? != tokens(&format!("const _: fn() = || {{let _ = {name}::<{left},{right}>;}};"))? {
        return Ok(None);
    }
    Ok(Some(format!(
        "const _: () = ::core::assert!(::core::mem::size_of::<{left}>() == ::core::mem::size_of::<{primitive}>());"
    )))
}

struct Edit {
    range: Range<usize>,
    witness: String,
    replacement: String,
    report: Value,
}

fn translate(call: &Call, facts: &Facts) -> Result<Option<Edit>> {
    let (false, Some(text), Some((op, x, y))) = (facts.rejected, &facts.expansion, &facts.typed) else {
        return Ok(None);
    };
    let primitive = format!("::core::primitive::{y}");
    let (kind, replacement) = match op.as_str() {
        "local" if x == y => ("type equality", equality(text, call, &primitive)?),
        "size" => ("size equality", size(text, call, &primitive)?),
        _ => return Ok(None),
    };
    let Some(replacement) = replacement else { return Ok(None) };
    // Check both names in the consumer's own scope. Macro hygiene may have
    // bound an identically spelled path to a different type.
    let witness = [(&call.left,x),(&call.right,y)].map(|(ty,resolved)|format!(
        "const _: () = {{ let _: ::core::option::Option<{ty}> = ::core::option::Option::<::core::primitive::{resolved}>::None; }};"
    )).concat();
    let report = json!({"start":call.range.start,"end":call.range.end,"operation":kind,
        "types":[call.left,call.right],"resolved":[x,y],"expansion_sha256":digest_bytes(text.as_bytes())});
    Ok(Some(Edit { range: call.range.clone(), witness, replacement, report }))
}

pub(crate) fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<Option<Value>> {
    if p.test || p.dev_names.is_empty() {
        return Ok(None);
    }
    let file = src.join("lib.rs");
    let text = fs::read_to_string(&file)?;
    if !text.contains('!') || !p.dev_names.iter().any(|n| text.contains(n)) {
        return Ok(None);
    }
    let calls = calls(&file, p, &text);
    if calls.is_empty() {
        return Ok(None);
    }
    let (rows, _) = super::TestScope::inspect(id, p, r, || r.test_checks(id, p, src))?;
    let Some(rows) = rows else { return Ok(None) };
    let facts = collect(&rows, &calls)?;
    let mut edits = vec![];
    for call in calls {
        if let Some(f) = facts.get(&call.site)
            && let Some(edit) = translate(&call, f)?
        {
            edits.push(edit)
        }
    }
    if edits.is_empty() {
        return Ok(None);
    }
    ensure!(r.test_evidence(p)?.is_some(), "type checks require locked development inputs");
    r.check_lints(id, p, src, true)?;
    let original = r.qualified_mir(id, p, src, false)?;
    let mut witnesses = text.clone();
    let mut output = text.clone();
    for e in edits.iter().rev() {
        witnesses.insert_str(e.range.end, &e.witness);
        output.replace_range(e.range.clone(), &e.replacement);
    }
    fs::write(&file, witnesses)?;
    r.check_lints(id, p, src, true).context("checking types outside macro hygiene")?;
    fs::write(&file, &output)?;
    for test in [false, true] {
        r.check_lints(id, p, src, test)?;
    }
    ensure!(original == r.qualified_mir(id, p, src, false)?, "test assertions changed library MIR");
    Ok(Some(json!({"rule":"compile-time primitive checks","classification":"experimental",
        "file":"lib.rs","before":digest_bytes(text.as_bytes()),"after":digest_bytes(output.as_bytes()),
        "sites":edits.into_iter().map(|e|e.report).collect::<Vec<_>>(),
        "verification":"Resolved macro expansions, original and rewritten tests, independent type witnesses and unchanged library MIR",
        "limit":"Only direct numeric checks in root test modules. The second type is fixed to the locked dev dependency for this target."})))
}
