//! Rust's include! can splice arbitrary code into its caller. Support only
//! source-local tables whose contents do not depend on the inclusion site.
use super::{Package, Path, Resolver, Result, Value, edited, ensure, fs, json, reports, resolve};
use anyhow::Context;
use std::{ops::Range, path::PathBuf};
use syn::{Expr, Item, ItemMacro, LitStr, Type, spanned::Spanned};

fn data(e: &Expr) -> bool {
    match e {
        Expr::Lit(v) => v.attrs.is_empty(),
        Expr::Unary(v) => v.attrs.is_empty() && matches!(v.op, syn::UnOp::Neg(_)) && data(&v.expr),
        Expr::Paren(v) => v.attrs.is_empty() && data(&v.expr),
        Expr::Array(v) => v.attrs.is_empty() && v.elems.iter().all(data),
        Expr::Tuple(v) => v.attrs.is_empty() && v.elems.iter().all(data),
        Expr::Reference(v) => v.attrs.is_empty() && v.mutability.is_none() && data(&v.expr),
        Expr::Repeat(v) => v.attrs.is_empty() && data(&v.len) && data(&v.expr),
        _ => false,
    }
}

fn plain(ty: &Type) -> bool {
    match ty {
        Type::Reference(r) => r.mutability.is_none() && plain(&r.elem),
        Type::Array(a) => data(&a.len) && plain(&a.elem),
        Type::Slice(s) => plain(&s.elem),
        Type::Tuple(t) => t.elems.iter().all(plain),
        Type::Path(p) => p.qself.is_none() && p.path.get_ident().is_some(),
        _ => false,
    }
}

// Binding generators often publish constants by referring to a name in
// another module. No calls, generic arguments, qualified projections,
// blocks or macros can enter through this path. Expansion and MIR must
// still agree in both compiler modes, including the resolved initializer.
fn alias(e: &Expr) -> bool {
    let value = match e {
        Expr::Cast(c)
            if c.attrs.is_empty()
                && matches!(&*c.ty, Type::Path(p) if p.qself.is_none() && p.path.get_ident().is_some()) =>
        {
            &*c.expr
        }
        e => e,
    };
    matches!(value, Expr::Path(p) if p.attrs.is_empty()
        && p.qself.is_none() && p.path.segments.len() >= 2
        && p.path.segments.iter().all(|s| s.arguments.is_none()))
}

fn table(text: &str) -> Result<(String, usize)> {
    let syntax = syn::parse_file(text)?;
    let aliases = syntax.items.iter().filter(|i| matches!(i, Item::Const(c) if alias(&c.expr))).count();
    ensure!(
        syntax.shebang.is_none()
            && syntax.attrs.is_empty()
            && !syntax.items.is_empty()
            && syntax.items.iter().all(|item| match item {
                Item::Static(s) =>
                    s.attrs.is_empty()
                        && matches!(s.mutability, syn::StaticMutability::None)
                        && plain(&s.ty)
                        && data(&s.expr),
                Item::Const(c) =>
                    c.attrs.is_empty()
                        && c.generics.params.is_empty()
                        && c.generics.where_clause.is_none()
                        && plain(&c.ty)
                        && (data(&c.expr) || (matches!(&*c.ty, Type::Path(_)) && alias(&c.expr))),
                _ => false,
            }),
        "include! requires immutable literal table items or simple constant aliases"
    );
    // Leave following line numbers intact. Every token, including all
    // literal spellings, must survive re-lexing and compiler expansion.
    let tokens: proc_macro2::TokenStream = text.parse().map_err(|_| anyhow::anyhow!("invalid table tokens"))?;
    let line = tokens.to_string();
    ensure!(!line.contains(['\n', '\r']), "multi-line literal in included data");
    Ok((line, aliases))
}

struct Site {
    arg: Range<usize>,
    call: Range<usize>,
    file: PathBuf,
    input: String,
    line: usize,
}

pub(crate) fn selected_root(
    src: &Path,
    id: &str,
    p: &Package,
    r: &Resolver<'_>,
    text: &str,
    calls: &[&ItemMacro],
) -> Result<Vec<bool>> {
    let scratch = tempfile::tempdir()?;
    let mut trial = text.to_owned();
    let mut probes = Vec::new();
    for i in 0..=calls.len() {
        // The last probe is unconditional. This checks that the inventory
        // includes core's built-in and the spelling of our temporary paths.
        let path = scratch.path().canonicalize()?.join(i.to_string());
        fs::write(&path, "")?;
        if let Some(item) = calls.get(i) {
            for attr in &item.attrs {
                ensure!(attr.path().is_ident("cfg"), "unsupported attribute on root include");
                trial.push('\n');
                trial.push_str(&text[attr.span().byte_range()]);
            }
        }
        trial.push_str(&format!("\nconst _: &[u8] = ::core::include_bytes!({path:?});\n"));
        probes.push(format!("{path:?}"));
    }
    let file = src.join("lib.rs");
    fs::write(&file, trial)?;
    let observe = |test| -> Result<Vec<bool>> {
        let reads = r.reads(id, p, src, test)?;
        let mut seen = probes.iter().map(|name| reads.contains(name)).collect::<Vec<_>>();
        ensure!(seen.pop() == Some(true), "missing root include selection probe");
        Ok(seen)
    };
    let active = observe(false)?;
    ensure!(active == observe(true)?, "root includes depend on cfg(test)");
    fs::write(file, text)?;
    Ok(active)
}

pub fn stage(src: &Path, p: &Package, id: &str, resolver: &Resolver<'_>) -> Result<Vec<Value>> {
    let mut files = vec![];
    crate::specialize::files(src, &mut files)?;
    files.sort();
    let mut candidates = vec![];
    for file in files {
        let text = fs::read_to_string(&file)?;
        if !text.contains("include") {
            continue;
        }
        // Other files may be expressions or macro fragments, not modules.
        let Ok(syntax) = syn::parse_file(&text) else { continue };
        let mut sites = vec![];
        let calls = syntax
            .items
            .iter()
            .filter_map(|item| match item {
                Item::Macro(m)
                    if m.mac.path.is_ident("include")
                        && m.ident.is_none()
                        && (m.attrs.is_empty()
                            || (file == src.join("lib.rs") && m.attrs.iter().all(|a| a.path().is_ident("cfg"))))
                        && m.mac.parse_body::<LitStr>().is_ok() =>
                {
                    Some(m)
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        let active = if calls.iter().any(|m| !m.attrs.is_empty()) {
            selected_root(src, id, p, resolver, &text, &calls)?
        } else {
            vec![true; calls.len()]
        };
        let mut disabled = vec![];
        for (m, enabled) in calls.into_iter().zip(active) {
            let lit = m.mac.parse_body::<LitStr>()?;
            let input = lit.value();
            if !enabled {
                disabled.push((m.span().byte_range(), input, m.span().start().line));
                continue;
            }
            let (target, _) = resolve(src, src, file.parent().unwrap().strip_prefix(src)?, &input)?;
            sites.push(Site {
                arg: lit.span().byte_range(),
                call: m.span().byte_range(),
                file: target,
                input,
                line: m.span().start().line,
            });
        }
        if !sites.is_empty() || !disabled.is_empty() {
            candidates.push((file, text, sites, disabled));
        }
    }
    if candidates.is_empty() {
        return Ok(vec![]);
    }
    let mut baseline = vec![];
    for test in [false, true] {
        baseline.push((
            test,
            resolver.reads(id, p, src, test)?,
            resolver.expansion(id, p, src, test, false)?,
            resolver.mir_mode(id, p, src, test)?,
        ));
    }
    let mut changes = vec![];
    let mut final_sources = vec![];
    let mut witnesses = vec![];
    for (file, text, sites, disabled) in candidates {
        let mut probe = vec![];
        let mut final_edits = vec![];
        for (range, input, line) in disabled {
            let original = &text[range.clone()];
            ensure!(original.is_ascii(), "cannot preserve inactive include coordinates");
            let blank = original.chars().map(|c| if c.is_ascii_whitespace() { c } else { ' ' }).collect();
            final_edits.push((range, blank));
            changes.push(json!({"rule":"inactive table include","file":file.strip_prefix(src)?,"line":line,
                "input":input,"directive_sha256":reports::digest_bytes(original.as_bytes()),
                "retained_coordinates":true,"checked":["library","test"]}));
        }
        for site in sites {
            let path = site.file.canonicalize().context("included table is missing")?;
            let key = format!("{path:?}");
            ensure!(baseline.iter().any(|(_, reads, ..)| reads.contains(&key)), "unconfirmed include! input");
            let content = fs::read_to_string(&path)?;
            let (replacement, aliases) =
                table(&content).with_context(|| format!("checking included table {}", site.input))?;
            let copy = tempfile::NamedTempFile::new_in(file.parent().unwrap())?;
            fs::write(copy.path(), &content)?;
            let copied = copy.path().canonicalize()?;
            probe.push((site.arg, format!("{:?}", copied.file_name().unwrap())));
            // No executable token in the input moves to a different line
            // or column if the one-line invocation ends the line. The new
            // item itself was restricted to inert literal initializers.
            let stable = !text[site.call.clone()].contains(['\n', '\r'])
                && text[site.call.end..].split('\n').next().unwrap().trim().is_empty();
            final_edits.push((site.call, replacement));
            let rule = if aliases == 0 { "include literal table" } else { "include constant aliases" };
            let mut change = json!({"rule":rule,"file":file.strip_prefix(src)?,"line":site.line,
                "retained_coordinates":stable,
                "input":site.input,"sha256":reports::digest_bytes(content.as_bytes()),"checked":["library","test"]});
            if aliases != 0 {
                change["aliases"] = json!(aliases);
            }
            changes.push(change);
            witnesses.push((key, format!("{copied:?}"), copy));
        }
        fs::write(&file, edited(text.clone(), probe)?)?;
        final_sources.push((file, edited(text, final_edits)?));
    }
    for (test, inputs, ..) in &baseline {
        let reads = resolver.reads(id, p, src, *test)?;
        for (path, copy, _) in &witnesses {
            ensure!(reads.contains(copy) == inputs.contains(path), "include! does not read its literal argument");
        }
    }
    drop(witnesses);
    for (path, text) in final_sources {
        fs::write(path, text)?;
    }
    for (test, _, expanded, mir) in baseline {
        // The pretty-printer can move ordinary comments from the module
        // to the include site. Compare every expanded token, including
        // doc attributes, punctuation spacing and literal contents.
        let after = resolver.expansion(id, p, src, test, false)?;
        ensure!(
            expanded == after || crate::expansion::tokens(&expanded)? == crate::expansion::tokens(&after)?,
            "include! changes Rust expansion in test={test}"
        );
        ensure!(mir == resolver.mir_mode(id, p, src, test)?, "include! changes Rust MIR");
    }
    Ok(changes)
}
