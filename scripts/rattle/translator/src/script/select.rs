//! Preserve a compiler-selected cfg_select! expression. The pinned Rust
//! compiler decides which condition wins. Insertion of private markers
//! also lets us prove that the macro really came from core.
use super::{BTreeSet, Context, Expr, Meta, Package, Path, Range, Result, Token, Value, Visit, ensure, fs, json};
use crate::resolve::Resolver;
use syn::{Macro, braced, ext::IdentExt, parse::ParseStream, spanned::Spanned};

const PREFIX: &str = "__BALD_CFG_ARM_";

struct Arm {
    range: Range<usize>,
    expression: Range<usize>,
}

fn arms(input: ParseStream<'_>) -> syn::Result<Vec<Arm>> {
    let mut arms = vec![];
    while !input.is_empty() {
        if input.peek(Token![_]) {
            input.parse::<Token![_]>()?;
        } else {
            input.parse::<Meta>()?;
        }
        input.parse::<Token![=>]>()?;
        let content;
        let braces = braced!(content in input);
        let expr = content.parse::<Expr>()?;
        if !content.is_empty() || !matches!(expr, Expr::Path(_) | Expr::Lit(_) | Expr::Paren(_)) {
            return Err(content.error("expected one path, literal or parenthesized cfg_select expression"));
        }
        arms.push(Arm {
            range: braces.span.open().byte_range().end..braces.span.close().byte_range().start,
            expression: expr.span().byte_range(),
        });
        input.parse::<Option<Token![,]>>()?;
    }
    Ok(arms)
}

#[derive(Default)]
struct Sites<'a>(Vec<&'a Macro>);
impl<'a> Sites<'a> {
    fn add(&mut self, mac: &'a Macro) {
        if mac.path.segments.last().is_some_and(|s| s.ident.unraw() == "cfg_select") {
            self.0.push(mac);
        }
    }
}
impl<'a> Visit<'a> for Sites<'a> {
    fn visit_expr_macro(&mut self, expr: &'a syn::ExprMacro) {
        self.add(&expr.mac);
    }
    fn visit_stmt_macro(&mut self, stmt: &'a syn::StmtMacro) {
        self.add(&stmt.mac);
    }
}

fn select(
    path: &Path,
    original: &str,
    mac: &Macro,
    query: impl Fn(bool) -> Result<String>,
) -> Result<(Range<usize>, Range<usize>, usize)> {
    let span = mac.span().byte_range();
    let arms = mac.parse_body_with(arms).context("unsupported cfg_select! syntax")?;
    ensure!(!arms.is_empty(), "no cfg_select! arms");
    let mut probe = original.to_owned();
    for (n, arm) in arms.iter().enumerate().rev() {
        probe.insert_str(arm.range.end, " }");
        probe.insert_str(arm.range.start, &format!("{{ const {PREFIX}{n}: () = (); "));
    }
    fs::write(path, probe)?;
    let which = |test| -> Result<usize> {
        let output = query(test)?;
        let call = format!("{}:{}", path.display(), span.start);
        let rows: Vec<_> = output.trim_end_matches('\n').split('\t').collect();
        let ["arm", marker, location] = rows.as_slice() else {
            anyhow::bail!("expected a single core cfg_select! expression at {call} in test={test}");
        };
        ensure!(*location == call, "unrelated cfg_select! site {location}");
        let n = marker.strip_prefix(PREFIX).context("invalid selection marker")?.parse::<usize>()?;
        ensure!(n < arms.len(), "invalid cfg_select! arm");
        Ok(n)
    };
    let selected = which(false).and_then(|n| {
        ensure!(n == which(true)?, "cfg_select! chooses different library and test expressions");
        Ok(n)
    });
    fs::write(path, original)?;
    let n = selected?;
    Ok((span, arms[n].expression.clone(), n))
}

fn absolute(mac: &Macro) -> bool {
    mac.path.leading_colon.is_none()
        && mac.path.segments.len() == 2
        && mac.path.segments[0].ident == "crate"
        && mac.path.segments.iter().all(|s| s.arguments.is_empty())
}

fn local_selector(src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<bool> {
    let library = r.root_selectors(id, p, src, false)?;
    let tests = r.root_selectors(id, p, src, true)?;
    ensure!(library == tests, "different crate::cfg_select! definitions under cfg(test)");
    let mut rows = library.lines();
    let local = match rows.next() {
        Some("complete") => false,
        Some(row) if row.starts_with("local\t") && rows.next() == Some("complete") => true,
        _ => anyhow::bail!("ambiguous root macro for crate::cfg_select!"),
    };
    ensure!(rows.next().is_none(), "extra root selector evidence");
    Ok(local)
}

pub(crate) fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<Vec<Value>> {
    let mut paths = vec![];
    crate::specialize::files(src, &mut paths)?;
    paths.sort();
    let mut edits = vec![];
    let mut results = vec![];
    let mut local = None;
    for path in paths {
        let text = fs::read_to_string(&path)?;
        if !text.contains("cfg_select") {
            continue;
        }
        let syntax = syn::parse_file(&text).context("parsing potential cfg_select! expression")?;
        let mut sites = Sites::default();
        sites.visit_file(&syntax);
        // Don't interpret an unrelated macro's input as a cfg grammar.
        // Keep every token of local absolute calls for Rattle to expand.
        if sites.0.iter().any(|mac| absolute(mac)) {
            if local.is_none() {
                local = Some(local_selector(src, id, p, r)?);
            }
            if local == Some(true) {
                sites.0.retain(|mac| !absolute(mac));
            }
        }
        if sites.0.is_empty() {
            continue;
        }
        ensure!(!text.contains(PREFIX), "cfg_select! marker name conflict");
        let mut replacement = text.as_bytes().to_vec();
        let mut seen = BTreeSet::new();
        for mac in sites.0 {
            let (all, keep, n) = select(&path, &text, mac, |test| r.cfg_selection(id, p, src, test))?;
            ensure!(
                seen.insert(all.start) && all.start <= keep.start && keep.end <= all.end,
                "ambiguous cfg_select! span"
            );
            // Preserve the selected bytes and every line/byte offset
            // for subsequent compiler checks and source diagnostics.
            for i in all.clone() {
                if !keep.contains(&i) && !matches!(replacement[i], b'\n' | b'\r') {
                    replacement[i] = b' ';
                }
            }
            results.push(json!({"rule":"cfg_select expression","classification":"compatibility",
                "file":path.strip_prefix(src)?,"byte":all.start,"arm":n,"checked":["library","test"],
                "expression_sha256":crate::reports::digest_bytes(&text.as_bytes()[keep])}));
        }
        edits.push((path, replacement));
    }
    if edits.is_empty() {
        return Ok(vec![]);
    }
    let snapshot = |test| -> Result<_> {
        // The pretty-printer preserves blank lines at an unexpanded
        // expression. Compare token trees so whitespace *inside* a
        // literal still counts, then also check resolved control flow.
        let tokens = r
            .expansion(id, p, src, test, false)?
            .parse::<proc_macro2::TokenStream>()
            .map_err(|_| anyhow::anyhow!("invalid expansion while checking cfg_select!"))?;
        Ok((tokens.to_string(), r.qualified_mir(id, p, src, test)?))
    };
    let before = [snapshot(false)?, snapshot(true)?];
    for (path, bytes) in edits {
        fs::write(path, bytes)?;
    }
    for (test, reference) in [false, true].into_iter().zip(before) {
        let (expanded, mir) = snapshot(test)?;
        ensure!(reference.0 == expanded, "changed cfg_select! expansion in test={test}");
        ensure!(reference.1 == mir, "changed cfg_select! MIR in test={test}");
    }
    Ok(results)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::Graph;

    #[test]
    fn distinguish_local_qualified_macros_and_core_reexports() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let src = tmp.path().join("src");
        fs::create_dir(&src)?;
        let file = src.join("lib.rs");
        let graph = Graph::new();
        let r = Resolver::new(&graph)?;
        let p = Package { src: src.clone(), edition: "2021".into(), ..Default::default() };
        let local = r#"
macro_rules! choose { ($name:ident) => { $name += 47; }; }
pub(crate) use choose as cfg_select;
pub fn local()->u32 {
    let mut n=3;
    crate::cfg_select! { n }
    n
}
"#;
        fs::write(&file, local)?;
        assert!(apply(&src, "custom", &p, &r)?.is_empty());
        assert_eq!(fs::read_to_string(&file)?, local);
        let builtin = "pub fn builtin()->u32 { core::cfg_select!{ unix=>{1} _=>{2} } }";
        fs::write(&file, format!("{local}\n{builtin}"))?;
        let selected = apply(&src, "custom", &p, &r)?;
        assert_eq!(selected.len(), 1);
        let after = fs::read_to_string(&file)?;
        assert!(after.starts_with(local) && !after.contains("core::cfg_select!"));
        fs::write(&file, format!("use core::cfg_select;\n{}", builtin.replace("core::", "crate::")))?;
        assert_eq!(apply(&src, "custom", &p, &r)?.len(), 1);
        assert!(!fs::read_to_string(&file)?.contains("crate::cfg_select!"));
        let divergent = r#"
#[cfg(test)] use core::cfg_select;
#[cfg(not(test))] macro_rules! choose { ($($t:tt)*) => { 3 }; }
#[cfg(not(test))] pub(crate) use choose as cfg_select;
pub fn f()->u8{let x=crate::cfg_select!{_=>{3}};x}
"#;
        fs::write(&file, divergent)?;
        let error = apply(&src, "custom", &p, &r).unwrap_err();
        ensure!(format!("{error:#}").contains("different crate::cfg_select!"), "{error:#}");
        assert_eq!(fs::read_to_string(&file)?, divergent);
        Ok(())
    }

    #[test]
    fn only_the_active_builtin_in_both_configurations() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let src = tmp.path().join("space here");
        fs::create_dir(&src)?;
        let file = src.join("lib.rs");
        let graph = Graph::new();
        let r = Resolver::new(&graph)?;
        let p = Package { src: src.clone(), edition: "2024".into(), ..Default::default() };
        let original = r#"
const A:u32=17;
pub fn f()->u32 {
    let first=cfg_select! {
        target_os="windows" => { 4 }
        target_os="linux" => { A }
        unix => { 3 }
        _ => { 0 }
    };
    let second=core::cfg_select!{target_env="musl"=>{6} _=>{(1+2)}};
    first+second+line!()
}
"#;
        fs::write(&file, original)?;
        let result = apply(&src, "sample", &p, &r)?;
        let changed = fs::read_to_string(&file)?;
        assert_eq!(result.len(), 2);
        assert_eq!(result[0]["arm"], 1);
        assert_eq!(result[1]["arm"], 1);
        assert!(!changed.contains("cfg_select") && changed.contains("(1+2)") && !changed.contains(PREFIX));
        assert_eq!(original.len(), changed.len());
        assert_eq!(original.find("line!"), changed.find("line!"));
        assert!(apply(&src, "sample", &p, &r)?.is_empty());
        for (code, why) in [
            ("pub fn test()->u8 { let n=cfg_select!{ test=>{1} _=>{2} };n }", "different library"),
            ("macro_rules! cfg_select { ($($x:tt)*)=>{3} } pub fn f()->u8{let n=cfg_select!{_=>{3}};n}", "single core"),
            (
                "macro_rules! cfg_select { ($($x:tt)*)=>{core::cfg_select!{$($x)*}} } pub fn f()->u8{let n=cfg_select!{_=>{3}};n}",
                "single core",
            ),
            ("pub fn test()->u8 { let n=cfg_select!{ _=>{1+2} };n }", "unsupported cfg_select"),
            ("pub fn test()->u8 { let n=cfg_select!{ _=>{2} };n } const __BALD_CFG_ARM_0:()=();", "conflict"),
        ] {
            fs::write(&file, code)?;
            let e = apply(&src, "sample", &p, &r).unwrap_err();
            assert!(format!("{e:#}").contains(why), "{code}: {e:#}");
            assert_eq!(fs::read_to_string(&file)?, code);
        }
        Ok(())
    }
}
