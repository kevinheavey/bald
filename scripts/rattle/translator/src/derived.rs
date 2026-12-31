//! Evaluate a closed set of dependent constants in concrete trait impls.
//! Follow rustc's resolved references backwards, including macro expansions.
use crate::{graph::Package, resolve::Resolver};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    ops::Range,
    path::Path,
};
use syn::{Expr, GenericParam, Generics, ImplItem, Item, Signature, Stmt, Visibility, spanned::Spanned};

#[derive(Default)]
struct Index {
    functions: BTreeMap<String, Function>,
    needs: Vec<Need>,
}
struct Function {
    file: usize,
    at: usize,
    param: String,
    ty: String,
    has_where: bool,
}
struct Need {
    file: usize,
    key: String,
    param: String,
    ty: String,
    range: Range<usize>,
    expr: String,
    line: usize,
    assertion: Option<String>,
    operands: Vec<String>,
    declaration: String,
}
fn param<'a>(g: &'a Generics, text: &str) -> Option<(&'a syn::Ident, String)> {
    let mut params = g.const_params();
    let c = params.next()?;
    let ty = &text[c.ty.span().byte_range()];
    (params.next().is_none() && matches!(ty, "u8" | "u16" | "u32" | "u64" | "usize")).then(|| (&c.ident, ty.into()))
}

struct Source {
    key: String,
    text: String,
    file: usize,
}
impl Source {
    fn loc(&self, id: &syn::Ident) -> String {
        format!("{}:{}", self.key, id.span().byte_range().start)
    }
    // Record every operand so a same-named block constant or import
    // cannot silently become a generic parameter in the lifted helper.
    fn operands(&self, expr: &Expr, n: &syn::Ident) -> Option<Vec<String>> {
        let mut sites = Vec::new();
        let mut pending = vec![expr];
        while let Some(e) = pending.pop() {
            match e {
                Expr::Path(p) if p.attrs.is_empty() && p.qself.is_none() && p.path.is_ident(n) => {
                    sites.push(self.loc(&p.path.segments[0].ident))
                }
                Expr::Lit(l) if l.attrs.is_empty() && matches!(l.lit, syn::Lit::Int(_)) => {}
                Expr::Binary(b) if b.attrs.is_empty() => pending.extend([b.left.as_ref(), b.right.as_ref()]),
                Expr::Paren(p) if p.attrs.is_empty() => pending.push(&p.expr),
                _ => return None,
            }
        }
        (!sites.is_empty()).then_some(sites)
    }

    fn function(&self, index: &mut Index, sig: &Signature, block: &syn::Block, parent: &Generics, method: bool) {
        let own = param(&sig.generics, &self.text);
        if own.is_some() && parent.const_params().next().is_some() {
            return;
        }
        let Some((n, ty)) = own.or_else(|| param(parent, &self.text)) else { return };
        let key = self.loc(&sig.ident);
        let clause = sig.generics.where_clause.as_ref();
        let at = block.brace_token.span.open().byte_range().start;
        index.functions.insert(
            key.clone(),
            Function { file: self.file, at, param: n.to_string(), ty: ty.clone(), has_where: clause.is_some() },
        );
        // Private free helpers have a separate direct-call specialization pass.
        if !method {
            return;
        }
        for stmt in &block.stmts {
            let Stmt::Expr(Expr::Const(c), _) = stmt else { continue };
            let [Stmt::Macro(m)] = c.block.stmts.as_slice() else { continue };
            if !m.mac.path.is_ident("assert") || !c.attrs.is_empty() || !m.attrs.is_empty() {
                continue;
            }
            let Ok(expr) = m.mac.parse_body::<Expr>() else { continue };
            let Some(operands) = self.operands(&expr, n) else { continue };
            index.needs.push(Need {
                file: self.file,
                key: key.clone(),
                param: n.to_string(),
                ty: ty.clone(),
                range: c.span().byte_range(),
                expr: self.text[c.block.span().byte_range()].into(),
                line: c.const_token.span.start().line,
                operands,
                declaration: self.loc(n),
                assertion: Some(self.loc(&m.mac.path.segments[0].ident)),
            });
        }
    }
    fn collect(&self, idx: &mut Index) -> Result<()> {
        let tree = syn::parse_file(&self.text)?;
        for item in &tree.items {
            match item {
                Item::Fn(f) => self.function(idx, &f.sig, &f.block, &Generics::default(), false),
                Item::Impl(i) if i.trait_.is_none() => {
                    for elem in &i.items {
                        match elem {
                            ImplItem::Fn(f) => self.function(idx, &f.sig, &f.block, &i.generics, true),
                            ImplItem::Const(c)
                                if matches!(c.vis, Visibility::Inherited)
                                    && c.attrs.is_empty()
                                    && i.attrs.is_empty()
                                    && i.generics.params.len() == 1
                                    && matches!(&i.generics.params[0], GenericParam::Const(_))
                                    && i.generics.where_clause.is_none() =>
                            {
                                let Some((n, ty)) = param(&i.generics, &self.text) else { continue };
                                // Direct parameter forwarding is already legal in Rattle.
                                if matches!(&c.expr, Expr::Path(_)) {
                                    continue;
                                }
                                let Some(operands) = self.operands(&c.expr, n) else { continue };
                                let ret = &self.text[c.ty.span().byte_range()];
                                if ret != ty {
                                    continue;
                                }
                                idx.needs.push(Need {
                                    file: self.file,
                                    key: self.loc(&c.ident),
                                    param: n.to_string(),
                                    operands,
                                    declaration: self.loc(n),
                                    ty,
                                    range: c.span().byte_range(),
                                    line: c.ident.span().start().line,
                                    expr: self.text[c.expr.span().byte_range()].into(),
                                    assertion: None,
                                });
                            }
                            _ => {}
                        }
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }
}

// A macro argument can retain an ordinary source span but also be consumed
// as token data. Only edit paths visible directly in the unexpanded syntax.
#[derive(Default)]
struct Paths(BTreeSet<(usize, usize)>);
impl<'a> syn::visit::Visit<'a> for Paths {
    fn visit_expr_path(&mut self, path: &'a syn::ExprPath) {
        let r = path.span().byte_range();
        self.0.insert((r.start, r.end));
        syn::visit::visit_expr_path(self, path);
    }
}
impl Source {
    fn direct_paths(&self) -> Result<Paths> {
        use syn::visit::Visit;
        let mut paths = Paths::default();
        paths.visit_file(&syn::parse_file(&self.text)?);
        Ok(paths)
    }
}

type Edits = BTreeMap<usize, Vec<(Range<usize>, String)>>;
fn rewrite(files: &[Source], idx: &Index, records: &str, src: &Path) -> Result<(Edits, Vec<Value>)> {
    let mut edges = BTreeMap::<_, Vec<_>>::new();
    let mut public = BTreeSet::new();
    let mut operands = BTreeSet::new();
    let mut patterns = BTreeSet::new();
    let mut assertions = BTreeSet::new();
    let mut definitions = BTreeMap::new();
    let mut paths = BTreeMap::new();
    for line in records.lines() {
        match line.split('\t').collect::<Vec<_>>().as_slice() {
            ["operand", site, decl] => {
                operands.insert((*site, *decl));
            }
            ["pattern", key] => {
                patterns.insert(*key);
            }
            ["assert", site] => {
                assertions.insert(*site);
            }
            ["def", key] => {
                *definitions.entry(*key).or_insert(0) += 1;
            }
            ["edge", to, from, value] => edges.entry(*to).or_default().push((*from, *value)),
            ["export", key] => {
                public.insert(*key);
            }
            _ => {}
        }
    }
    let mut edits = Edits::new();
    let mut bounds = BTreeMap::<_, BTreeSet<_>>::new();
    let mut report = vec![];
    let root = files.iter().position(|f| Path::new(&f.key) == src.join("lib.rs")).context("missing crate root")?;
    for (i, need) in idx.needs.iter().enumerate() {
        let file = &files[need.file];
        if let Some(site) = &need.assertion {
            ensure!(assertions.contains(site.as_str()), "shadowed or unresolved assert! at {site}");
        } else {
            ensure!(!patterns.contains(need.key.as_str()), "associated constant used in a pattern at {}", need.key);
        }
        for site in &need.operands {
            ensure!(
                operands.contains(&(site.as_str(), need.declaration.as_str())),
                "shadowed or unresolved const parameter at {site}"
            );
        }
        let prefix = format!("RattleDerived{i}");
        ensure!(files.iter().all(|f| !f.text.contains(&prefix)), "generated marker collision");
        let marker = format!("{prefix}Key");
        let mut values = BTreeSet::new();
        let mut pending = vec![(need.key.as_str(), need.param.as_str())];
        let mut seen = BTreeSet::new();
        let mut callers = vec![];
        while let Some((key, param)) = pending.pop() {
            if !seen.insert(key) {
                continue;
            }
            ensure!(definitions.get(key) == Some(&1), "expected one active definition for {key}");
            ensure!(!public.contains(key), "cannot restrict externally reachable generic {key}");
            if key != need.key || need.assertion.is_some() {
                let f = idx.functions.get(key).with_context(|| format!("unsupported generic caller {key}"))?;
                ensure!(f.param == param && f.ty == need.ty, "ambiguous const forwarding at {key}");
                bounds.entry(key).or_default().insert(format!("crate::{marker}<{param}>: crate::{prefix}"));
                callers.push(key.strip_prefix(&format!("{}/", src.display())).unwrap_or(key));
            }
            for &(caller, arg) in edges.get(key).with_context(|| format!("no resolved instantiations for {key}"))? {
                if let Some(p) = arg.strip_prefix('@') {
                    pending.push((caller, p));
                } else {
                    values.insert(arg.parse::<u64>().with_context(|| format!("unresolved argument for {key}"))?);
                }
            }
        }
        ensure!(!values.is_empty(), "no closed instantiation for {}", need.key);
        let n = &need.param;
        let ty = &need.ty;
        let ret = if need.assertion.is_none() { ty.as_str() } else { "()" };
        let mut declarations = format!(
            "\npub(crate) struct {marker}<const P:{ty}>;\npub(crate) trait {prefix} {{ const VALUE:{ret}; }}\n"
        );
        let helper = format!("__check_{prefix}");
        // Keep the original expression in its lexical module, evaluated by
        // both compilers. No host arithmetic or run-time assertions.
        let mut implementation =
            format!("\n#[allow(non_snake_case)]\nconst fn {helper}({n}:{ty})->{ret} {{ {} }}\n", need.expr);
        for v in &values {
            // An impl initializer alone may remain unevaluated until codegen.
            // Demand each projection during analysis, including dead callers.
            implementation.push_str(&format!("const _: {ret}=<crate::{marker}<{v}> as crate::{prefix}>::VALUE;\n"));
            implementation.push_str(&format!(
                "impl crate::{prefix} for crate::{marker}<{v}> {{const VALUE:{ret}={helper}({v});}}\n"
            ));
        }
        let access = format!("<crate::{marker}<{n}> as crate::{prefix}>::VALUE");
        let replacement = if need.assertion.is_none() {
            // A generic inherent constant forwarding a projection passes MIR but
            // fails Rattle proof checking. Refer directly to the trait constant.
            let mut count = 0;
            for line in records.lines() {
                let fields: Vec<_> = line.split('\t').collect();
                let ["read", key, start, end, arg] = fields.as_slice() else { continue };
                if *key != need.key {
                    continue;
                }
                let (file, lo) = start.rsplit_once(':').context("expanded associated constant")?;
                let (other, hi) = end.rsplit_once(':').context("expanded associated constant")?;
                ensure!(file == other, "ambiguous constant span");
                let source = files.iter().find(|f| f.key == file).context("constant reference outside crate")?;
                let range = lo.parse::<usize>()?..hi.parse::<usize>()?;
                if let std::collections::btree_map::Entry::Vacant(entry) = paths.entry(source.file) {
                    entry.insert(source.direct_paths()?);
                }
                ensure!(
                    paths[&source.file].0.contains(&(range.start, range.end)),
                    "associated constant read in opaque macro input or unsupported syntax at {start}"
                );
                let arg = arg.trim_start_matches('@');
                edits
                    .entry(source.file)
                    .or_default()
                    .push((range, format!("<crate::{marker}<{arg}> as crate::{prefix}>::VALUE")));
                count += 1;
            }
            ensure!(count > 0, "no matching associated constant references");
            String::new()
        } else {
            format!("{{let _ = {access};}}")
        };
        edits.entry(need.file).or_default().push((need.range.clone(), replacement));
        if root == need.file {
            declarations.push_str(&implementation);
        } else {
            let end = file.text.len();
            edits.entry(need.file).or_default().push((end..end, implementation));
        }
        let end = files[root].text.len();
        edits.entry(root).or_default().push((end..end, declarations));
        report.push(json!({"classification":"experimental","rule":"derived-constant","file":Path::new(&file.key).strip_prefix(src)?,"line":need.line,"expression":need.expr,"values":values,"bounded_callers":callers,"reason":"resolved const arguments propagated through private callers; concrete trait initializers enforce compile-time evaluation"}));
    }
    for (key, b) in bounds {
        let f = &idx.functions[key];
        let sep = if f.has_where {
            if files[f.file].text[..f.at].trim_end().ends_with(',') { " " } else { ", " }
        } else {
            " where "
        };
        edits
            .entry(f.file)
            .or_default()
            .push((f.at..f.at, format!("{sep}{} ", b.into_iter().collect::<Vec<_>>().join(", "))));
    }
    Ok((edits, report))
}

pub fn apply(src: &Path, id: &str, p: &Package, resolver: &Resolver<'_>) -> Result<Vec<Value>> {
    let mut paths = vec![];
    crate::specialize::files(src, &mut paths)?;
    paths.sort();
    let mut files = vec![];
    for path in paths {
        let text = fs::read_to_string(&path)?;
        files.push(Source { file: files.len(), key: path.display().to_string(), text });
    }
    let mut idx = Index::default();
    for f in &files {
        if crate::specialize::may_have_const_parameter(&f.text) {
            f.collect(&mut idx)?;
        }
    }
    if idx.needs.is_empty() {
        return Ok(vec![]);
    }
    let records = resolver.inspect(id, p, src)?;
    let (edits, report) = rewrite(&files, &idx, &records, src)?;
    for (file, mut changes) in edits {
        let f = &mut files[file];
        changes.sort_by_key(|x| x.0.start);
        ensure!(changes.windows(2).all(|w| w[0].0.end <= w[1].0.start), "overlapping generic edits");
        for (r, s) in changes.into_iter().rev() {
            f.text.replace_range(r, &s);
        }
        fs::write(&f.key, &f.text)?;
    }
    let checked = resolver.inspect(id, p, src).context("checking generated trait bounds and constant values")?;
    // Moving the assertion to the end of its module can change the macro
    // in scope. Check the actual generated call as well as the original.
    let assertions = checked.lines().filter_map(|l| l.strip_prefix("assert\t")).collect::<BTreeSet<_>>();
    for (i, need) in idx.needs.iter().enumerate() {
        if need.assertion.is_none() {
            continue;
        }
        let file = &files[need.file];
        let helper = format!("__check_RattleDerived{i}");
        let tree = syn::parse_file(&file.text)?;
        let site = tree
            .items
            .iter()
            .find_map(|item| {
                let Item::Fn(f) = item else { return None };
                if f.sig.ident != helper {
                    return None;
                }
                let [Stmt::Expr(Expr::Block(b), _)] = f.block.stmts.as_slice() else { return None };
                let [Stmt::Macro(m)] = b.block.stmts.as_slice() else { return None };
                Some(file.loc(&m.mac.path.segments[0].ident))
            })
            .context("missing generated assertion")?;
        ensure!(assertions.contains(site.as_str()), "generated assert! changed macro binding at {site}");
    }
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::Graph;

    #[test]
    fn unrelated_values_and_inferred_method_parameters() -> Result<()> {
        let graph = Graph::new();
        let resolver = Resolver::new(&graph)?;
        let pkg = Package { edition: "2024".into(), ..Default::default() };
        let src = tempfile::tempdir()?;
        let f = src.path().join("lib.rs");
        let forwarded = "struct A<const N:usize>; impl<const N:usize> A<N>{const N:usize=N;}";
        fs::write(&f, forwarded)?;
        assert!(apply(src.path(), "unrelated", &pkg, &resolver)?.is_empty());
        assert_eq!(fs::read_to_string(&f)?, forwarded);
        let code = r#"
 struct Bucket<const K: usize>;
 impl<const K:usize> Bucket<K>{
     const LIMIT:usize=(K+2)*3;
     fn limit(&self)->usize{
        const { assert!(K<30); };
        Self::LIMIT
     }
 }
 fn helper<const COUNT:usize>() -> usize { Bucket::<COUNT>.limit() }
 pub fn run() -> usize { helper::<7>()+helper::<19>() }
 "#;
        fs::write(&f, code)?;
        let report = apply(src.path(), "unrelated", &pkg, &resolver)?;
        assert_eq!(report.len(), 2);
        for r in report {
            assert_eq!(r["values"], json!([7, 19]));
        }
        let generated = fs::read_to_string(&f)?;
        assert!(generated.contains("assert!(K<30)"));
        assert!(generated.contains("Bucket<const K: usize>"));
        let exe = src.path().join("synthetic");
        let compile = || {
            std::process::Command::new("rustc").args(["--edition=2024", "--test"]).arg(&f).arg("-o").arg(&exe).output()
        };
        let harness = "\n#[test] fn result(){assert_eq!(run(),90);}";
        fs::write(&f, format!("{generated}{harness}"))?;
        let output = compile()?;
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        assert!(std::process::Command::new(&exe).status()?.success());
        fs::write(&f, code.replace("helper::<19>", "helper::<31>"))?;
        // Resolve a new, invalid argument rather than failing solely because
        // an impl is missing. Evaluation must reject the original assertion.
        let invalid = apply(src.path(), "unrelated", &pkg, &resolver).unwrap_err();
        assert!(format!("{invalid:#}").contains("assertion failed"), "{invalid:#}");
        fs::write(&f, code.replace("fn helper", "pub fn helper"))?;
        let err = apply(src.path(), "unrelated", &pkg, &resolver).unwrap_err();
        assert!(err.to_string().contains("externally reachable"), "{err:#}");
        fs::write(&f, code.replace("helper::<7>()+helper::<19>()", "1"))?;
        assert!(apply(src.path(), "unrelated", &pkg, &resolver).is_err());
        Ok(())
    }
    #[test]
    fn forwarded_reads_and_macro_calls_across_modules() -> Result<()> {
        let graph = Graph::new();
        let resolver = Resolver::new(&graph)?;
        let pkg = Package { edition: "2024".into(), ..Default::default() };
        let dir = tempfile::tempdir()?;
        let root = dir.path().join("lib.rs");
        let child = dir.path().join("nested.rs");
        let module = r#"
            struct Block<const N:u64>;
            impl<const N:u64> Block<N>{
                const LAST:u64=N*8-1;
                fn get()->u64 {
                    const {assert!(N==4 || N==8);};
                    Self::LAST
                }
            }
            macro_rules! invoke { ($n:ident) => { Block::<$n>::get() } }
            pub fn relay<const W:u64>() -> u64 where [u8;1]:Copy, {
                invoke!(W)+Block::<W>::LAST
            }
        "#;
        let main = r#"
            mod nested;
            fn pass<const WIDTH:u64>()->u64{nested::relay::<WIDTH>()}
            macro_rules! entry {($w:literal)=>{pass::<$w>()}}
            pub fn run()->[u64;3]{[entry!(8),pass::<4>(),entry!(8)]}
            #[test] fn result(){assert_eq!(run(),[126,62,126]);}
        "#;
        fs::write(&child, module)?;
        fs::write(&root, main)?;
        let check = || -> Result<()> {
            let exe = dir.path().join("check");
            let output = std::process::Command::new("rustc")
                .args(["--edition=2024", "--test"])
                .arg(&root)
                .arg("-o")
                .arg(&exe)
                .output()?;
            ensure!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
            ensure!(std::process::Command::new(exe).status()?.success(), "unexpected result");
            Ok(())
        };
        check()?;
        let changes = apply(dir.path(), "example", &pkg, &resolver)?;
        assert_eq!(changes.len(), 2);
        for row in changes {
            assert_eq!(row["values"], json!([4, 8]));
            assert_eq!(row["bounded_callers"].as_array().unwrap().len(), 3);
        }
        check()?;
        assert!(fs::read_to_string(&child)?.contains("invoke!(W)"));
        fs::write(&child, module)?;
        for expose in ["pub mod nested;", "mod nested; pub use nested::relay;"] {
            fs::write(&root, main.replace("mod nested;", expose))?;
            let error = apply(dir.path(), "example", &pkg, &resolver).unwrap_err();
            assert!(format!("{error:#}").contains("externally reachable"), "{error:#}");
        }
        Ok(())
    }

    #[test]
    fn reject_ambiguous_reads_and_shadowed_assertions() -> Result<()> {
        let graph = Graph::new();
        let resolver = Resolver::new(&graph)?;
        let pkg = Package { edition: "2024".into(), ..Default::default() };
        let dir = tempfile::tempdir()?;
        let file = dir.path().join("lib.rs");
        let reject = |code: &str, reason: &str| -> Result<()> {
            fs::write(&file, code)?;
            let error = apply(dir.path(), "example", &pkg, &resolver).unwrap_err();
            assert!(format!("{error:#}").contains(reason), "{error:#}");
            Ok(())
        };
        let head = "struct A<const N:u64>;impl<const N:u64> A<N>{const V:u64=N*2;}";
        for (body, why) in [
            (
                "trait Alternative{const V:u64;}impl Alternative for A<4>{const V:u64=5;} pub fn run()->bool{match A::<4>::V{A::<4>::V=>true,_=>false}}",
                "used in a pattern",
            ),
            (
                "macro_rules! data{($e:expr)=>{($e,stringify!($e))}} pub fn run()->(u64,&'static str){data!(A::<4>::V)}",
                "opaque macro input",
            ),
            ("macro_rules! read{()=>{A::<4>::V}} pub fn run()->u64{read!()}", "expanded associated constant"),
            (
                "macro_rules! make{()=>{fn via<const W:u64>()->u64{A::<W>::V}}} make!(); pub fn run()->u64{via::<4>()}",
                "unsupported generic caller",
            ),
        ] {
            reject(&format!("{head}{body}"), why)?;
        }
        let method = "struct A; impl A{fn f<const N:u64>(){const{assert!(N==4);};}} pub fn run(){A::f::<4>();}";
        reject(&method.replace("const{", "const N:u64=3; const{"), "shadowed or unresolved const parameter")?;
        let shadow = "macro_rules! assert{($e:expr)=>{()}}";
        reject(&format!("{shadow}{method}"), "shadowed or unresolved assert!")?;
        reject(&format!("{method}{shadow}"), "changed macro binding")?;
        reject(&method.replace("struct A;", "pub struct A;").replace("fn f", "pub fn f"), "externally reachable")?;
        Ok(())
    }

    #[test]
    fn invalid_relr_width_never_publishes() -> Result<()> {
        let graph = Graph::new();
        let resolver = Resolver::new(&graph)?;
        let tmp = tempfile::tempdir()?;
        let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../crates/bald-elf-relr/src");
        let src = tmp.path().join("input");
        crate::emit::copy(&source, &src)?;
        let pkg = Package { src, edition: "2024".into(), ..Default::default() };
        let root = pkg.src.join("lib.rs");
        let original = fs::read_to_string(&root)?;
        for width in [3, 16] {
            let input = original.replace("encode_words::<4>", &format!("encode_words::<{width}>"));
            assert_ne!(original, input);
            fs::write(&root, &input)?;
            let error =
                crate::emit::generate(tmp.path(), "bald-elf-relr", &pkg, &BTreeMap::new(), &resolver).unwrap_err();
            let msg = format!("{error:#}");
            assert!(msg.contains("assertion failed") && msg.contains("WORD == 4"), "{msg}");
            assert_eq!(fs::read_to_string(&root)?, input);
            assert!(!tmp.path().join("bald_translated").exists());
        }
        Ok(())
    }
}
