//! Match syntax only to compiler-resolved uses in the selected Cargo unit.
use crate::{graph::Package, resolve::Resolver};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    ops::Range,
    path::{Path, PathBuf},
};
use syn::{Expr, GenericParam, Item, PathArguments, spanned::Spanned, visit::Visit};

mod choices;
mod guards;

#[derive(Default)]
struct Syntax {
    calls: BTreeMap<usize, (String, Range<usize>)>,
    direct: BTreeMap<String, Vec<usize>>,
    inline_const: bool,
    unsafe_to_duplicate: bool,
}
impl<'ast> Visit<'ast> for Syntax {
    fn visit_expr_const(&mut self, e: &'ast syn::ExprConst) {
        self.inline_const = true;
        syn::visit::visit_expr_const(self, e);
    }
    // A nested item has its own identity, even across generic instantiations.
    // Macros may expand to items or observe the source location.
    fn visit_macro(&mut self, _: &'ast syn::Macro) {
        self.unsafe_to_duplicate = true;
    }
    fn visit_item(&mut self, item: &'ast Item) {
        self.unsafe_to_duplicate = true;
        syn::visit::visit_item(self, item);
    }

    fn visit_expr_call(&mut self, e: &'ast syn::ExprCall) {
        if let Expr::Path(path) = e.func.as_ref()
            && path.qself.is_none()
            && path.path.leading_colon.is_none()
            && path.path.segments.len() == 1
        {
            let start = path.path.segments[0].ident.span().byte_range().start;
            let seg = &path.path.segments[0];
            match &seg.arguments {
                PathArguments::AngleBracketed(args) if args.args.len() == 1 => {
                    self.calls.insert(start, (seg.ident.to_string(), start..args.gt_token.span.byte_range().end));
                }
                PathArguments::None => self.direct.entry(seg.ident.to_string()).or_default().push(start),
                _ => {}
            }
        }
        syn::visit::visit_expr_call(self, e);
    }
}
fn candidates(tree: &syn::File) -> impl Iterator<Item = &syn::ItemFn> {
    tree.items.iter().filter_map(|i| {
        let Item::Fn(f) = i else { return None };
        if !matches!(f.vis, syn::Visibility::Inherited) || f.sig.generics.const_params().next().is_none() {
            return None;
        }
        let mut syntax = Syntax::default();
        syntax.visit_block(&f.block);
        syntax.inline_const.then_some(f)
    })
}
// Conservative filter before parsing large generated constant tables. A
// const parameter follows an opening angle, comma, attribute, or comment.
// Uncertain cases (line comments or unusual whitespace) go to syn.
pub(crate) fn may_have_const_parameter(text: &str) -> bool {
    text.match_indices("const").any(|(at, _)| {
        let prefix = &text[..at];
        let previous = prefix.trim_end();
        previous.ends_with(['<', ',', ']', '/'])
            || (previous.len() < prefix.len()
                && prefix[previous.len()..].contains('\n')
                && previous.lines().next_back().is_some_and(|line| line.contains("//")))
    })
}
pub(crate) fn files(dir: &Path, paths: &mut Vec<PathBuf>) -> Result<()> {
    for e in fs::read_dir(dir)? {
        let path = e?.path();
        if path.is_dir() {
            files(&path, paths)?;
        } else if path.extension().is_some_and(|s| s == "rs") {
            paths.push(path);
        }
    }
    Ok(())
}
pub fn apply(src: &Path, id: &str, p: &Package, resolver: &Resolver<'_>) -> Result<Vec<Value>> {
    let mut paths = vec![];
    files(src, &mut paths)?;
    paths.sort();
    let mut changes = choices::apply(src, &paths, id, p, resolver)?;
    changes.extend(guards::apply(src, &paths, id, p, resolver)?);
    let unchanged_functions = changes.len();
    let mut resolutions = None;
    let mut expected = Vec::new();
    for path in paths {
        let text = fs::read_to_string(&path)?;
        if !may_have_const_parameter(&text) {
            continue;
        }
        let file = path.strip_prefix(src)?.display().to_string();
        let tree = syn::parse_file(&text).with_context(|| format!("parse {file}"))?;
        let mut edits = vec![];
        let mut symbols = BTreeMap::new();
        let mut syntax = Syntax::default();
        syntax.visit_file(&tree);
        for f in candidates(&tree) {
            let pos = f.sig.ident.span().start();
            let name = f.sig.ident.to_string();
            let location = format!("{file}:{}:{} ({name})", pos.line, pos.column + 1);
            if resolutions.is_none() {
                resolutions = Some(resolver.inspect(id, p, src)?);
            }
            let records = resolutions.as_deref().unwrap();
            let key = format!("{}:{}", path.display(), f.sig.ident.span().byte_range().start);
            let defs = records.lines().filter(|l| *l == format!("def\t{key}")).count();
            ensure!(defs == 1, "{location}: expected one active definition");
            let g = &f.sig.generics;
            ensure!(
                f.attrs.iter().all(|a| a.path().is_ident("doc"))
                    && g.params.len() == 1
                    && g.where_clause.is_none()
                    && f.sig.constness.is_none()
                    && f.sig.unsafety.is_none()
                    && f.sig.asyncness.is_none()
                    && f.sig.abi.is_none(),
                "{location}: unsupported helper signature"
            );
            let GenericParam::Const(param) = &g.params[0] else { unreachable!() };
            // A body-local constant cannot bind an argument or return type.
            // A signature macro can also introduce a reference invisibly.
            struct Signature<'a>(&'a syn::Ident, bool);
            impl<'ast> Visit<'ast> for Signature<'_> {
                fn visit_ident(&mut self, name: &'ast syn::Ident) {
                    use syn::ext::IdentExt;
                    self.1 |= name.unraw() == self.0.unraw();
                }
                fn visit_macro(&mut self, _: &'ast syn::Macro) {
                    self.1 = true;
                }
            }
            let mut signature = Signature(&param.ident, false);
            for arg in &f.sig.inputs {
                signature.visit_fn_arg(arg);
            }
            signature.visit_return_type(&f.sig.output);
            ensure!(!signature.1, "{location}: const-dependent or macro-generated signature");
            let ty = &text[param.ty.span().byte_range()];
            let mut body_syntax = Syntax::default();
            body_syntax.visit_block(&f.block);
            ensure!(
                matches!(ty, "usize" | "bool")
                    && param.default.is_none()
                    && param.attrs.is_empty()
                    && !body_syntax.unsafe_to_duplicate,
                "{location}: unsupported const type, nested item or macro"
            );
            let start = f.sig.fn_token.span.byte_range().start;
            let end = f.block.brace_token.span.close().byte_range().end;
            let body = f.block.brace_token.span.open().byte_range().end;
            let mut copies = BTreeMap::new();
            let mut sites = vec![];
            for record in records.lines().filter_map(|s| s.strip_prefix(&format!("use\t{key}\t"))) {
                let (site, value) = record.split_once('\t').context("invalid compiler record")?;
                let offset = site.strip_prefix(&format!("{}:", path.display())).and_then(|s| s.parse().ok());
                let (called, span) = offset.and_then(|at| syntax.calls.get(&at)).with_context(|| {
                    format!("{location}: expanded, indirect, qualified or cross-file use at {site}")
                })?;
                ensure!(
                    called == &name && (span.end <= start || span.start >= end),
                    "{location}: alias or recursive call"
                );
                let scalar = value
                    .parse::<u64>()
                    .with_context(|| format!("{location}: unresolved const argument at byte {}", span.start))?;
                let concrete = if ty == "bool" {
                    ensure!(scalar <= 1, "invalid bool");
                    (scalar == 1).to_string()
                } else {
                    scalar.to_string()
                };
                let symbol = format!("{name}_specialized_{concrete}");
                ensure!(!text.contains(&symbol), "{location}: generated name collision");
                copies.entry(symbol.clone()).or_insert_with(|| {
                    format!(
                        "{}{}{}\n    const {}: {} = {};{}",
                        &text[start..f.sig.ident.span().byte_range().start],
                        symbol,
                        &text[g.gt_token.unwrap().span.byte_range().end..body],
                        param.ident,
                        ty,
                        concrete,
                        &text[body..end]
                    )
                });
                *symbols.entry(symbol.clone()).or_insert(0usize) += 1;
                sites.push(json!({"byte":span.start,"value":concrete,"symbol":symbol}));
                edits.push((span.clone(), symbol));
            }
            ensure!(!copies.is_empty(), "{location}: no resolved calls");
            changes.push(json!({"classification":"experimental","rule":"private-const-specialization","reason":"inline const in private const-generic function; rustc resolved direct calls and scalar arguments","file":file,"line":pos.line,"column":pos.column+1,"function":name,"calls":sites}));
            edits.push((start..end, copies.into_values().collect::<Vec<_>>().join("\n\n")));
        }
        if !edits.is_empty() {
            edits.sort_by_key(|(r, _)| r.start);
            ensure!(edits.windows(2).all(|w| w[0].0.end <= w[1].0.start), "{file}: overlapping edits");
            let mut result = text;
            for (r, s) in edits.into_iter().rev() {
                result.replace_range(r, &s);
            }
            let rewritten = syn::parse_file(&result)?;
            // Verify every generated call resolves to its intended definition, even
            // when imports or macro expansion introduce additional bindings.
            let mut after = Syntax::default();
            after.visit_file(&rewritten);
            for item in rewritten.items {
                let Item::Fn(f) = item else { continue };
                let name = f.sig.ident.to_string();
                let Some(count) = symbols.remove(&name) else { continue };
                let def = f.sig.ident.span().byte_range().start;
                let uses = after.direct.remove(&name).unwrap_or_default();
                ensure!(uses.len() == count, "{file}: cannot locate all generated calls to {name}");
                for site in uses {
                    expected.push(format!("use\t{}:{def}\t{}:{site}\t?", path.display(), path.display()));
                }
            }
            ensure!(symbols.is_empty(), "{file}: missing generated definitions");
            fs::write(path, result)?;
        }
    }
    if changes.len() != unchanged_functions {
        let checked = resolver.inspect(id, p, src).context("checking specialized Rust")?;
        for record in expected {
            ensure!(
                checked.lines().any(|s| s == record),
                "specialized call resolved to the wrong definition: {record}"
            );
        }
    }
    Ok(changes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::Graph;
    #[test]
    fn resolve_by_definition_and_reject_uncertain_uses() -> Result<()> {
        let g = Graph::new();
        let resolver = Resolver::new(&g)?;
        let src = tempfile::tempdir()?;
        let file = src.path().join("lib.rs");
        let pkg = Package { edition: "2024".into(), ..Default::default() };
        let run = |body: &str| -> Result<String> {
            fs::write(&file, format!("// λ\nfn pick<const N: usize>() -> usize {{ const {{N}} }}\n{body}"))?;
            apply(src.path(), "unrelated", &pkg, &resolver)?;
            Ok(fs::read_to_string(&file)?)
        };
        let out = run(
            "const X:usize=5; fn g(){const X:usize=7; pick::<X>(); pick::<7>();} mod other{fn pick<const N:usize>(){} fn g(){pick::<3>();}}",
        )?;
        assert!(out.starts_with("// λ"));
        assert_eq!(out.matches("fn pick_specialized_").count(), 1);
        assert!(out.contains("const N: usize = 7;"));
        assert!(out.contains("pick::<3>()"));
        for (body, expected) in [
            ("fn g<const X:usize>(){pick::<X>();}", "unresolved const"),
            ("fn g(){let _fn=pick::<7>;}", "indirect"),
            ("fn g(){use pick as renamed; renamed::<7>();}", "alias"),
            ("macro_rules! call {()=>{pick::<7>()}} fn g(){call!();}", "expanded"),
            ("fn g(){self::pick::<7>();}", "qualified"),
            ("fn g(){pick::<7>();} fn pick_specialized_7(){}", "collision"),
        ] {
            let err = run(body).unwrap_err();
            assert!(format!("{err:#}").contains(expected), "{body} -> {err:#}");
        }
        for inner in ["static S:usize=0;", "let _=line!();"] {
            fs::write(&file, format!("fn f<const N:usize>(){{{inner} let _=const{{N}};}} fn g(){{f::<1>();}}"))?;
            let err = apply(src.path(), "other", &pkg, &resolver).unwrap_err();
            assert!(err.to_string().contains("nested item or macro"));
        }
        Ok(())
    }
}
