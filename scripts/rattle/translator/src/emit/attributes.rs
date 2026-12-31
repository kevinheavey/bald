//! Cargo passes the unit name to rustc. Rattle also takes its name from
//! the build rule and rejects Rust's redundant crate_name attribute.
use super::*;
use serde_json::Value;
use std::{ops::Range, path::PathBuf};
use syn::{parse::Parser, spanned::Spanned};

pub(super) fn locate(text: &str, id: &str) -> Result<Option<Range<usize>>> {
    if !text.contains("crate_name") {
        return Ok(None);
    }
    let plain = text.strip_prefix('\u{feff}').unwrap_or(text);
    let offset = text.len() - plain.len();
    let mut range = None;
    let inner = |input: syn::parse::ParseStream<'_>| {
        let attrs = syn::Attribute::parse_inner(input)?;
        input.parse::<proc_macro2::TokenStream>()?;
        Ok(attrs)
    };
    for attr in inner.parse_str(plain)? {
        if !attr.path().is_ident("crate_name") {
            continue;
        }
        ensure!(range.is_none(), "duplicate crate_name");
        let syn::Meta::NameValue(value) = &attr.meta else { anyhow::bail!("invalid crate_name") };
        let syn::Expr::Lit(syn::ExprLit { lit: syn::Lit::Str(name), attrs }) = &value.value else {
            anyhow::bail!("crate_name requires a literal")
        };
        ensure!(
            attrs.is_empty() && name.suffix().is_empty() && name.value() == id,
            "crate_name differs from the Cargo unit {id}"
        );
        let bytes = attr.span().byte_range();
        let r = offset + bytes.start..offset + bytes.end;
        let raw = text.get(r.clone()).context("invalid crate_name span")?;
        ensure!(raw.starts_with('#') && raw.ends_with(']'), "invalid crate_name text");
        range = Some(r);
    }
    Ok(range)
}

fn without_header(mut printed: String, id: &str) -> Result<String> {
    let mut range = locate(&printed, id)?.context("missing expanded crate_name")?;
    ensure!(
        printed[range.end..].starts_with('\n') && (range.start == 0 || printed[..range.start].ends_with('\n')),
        "unexpected crate_name expansion"
    );
    range.end += 1;
    printed.replace_range(range, "");
    Ok(printed)
}

pub(super) struct Site {
    pub(super) range: Range<usize>,
    pub(super) kind: &'static str,
    pub(super) selection: Option<String>,
}

pub(super) type Plan = BTreeMap<PathBuf, Vec<Site>>;

// rustc reproduces blank source lines near unexpanded definitions.
// Compare tokens, including literal contents and joint punctuation.
fn tokens(code: &str) -> Result<String> {
    let tokens = code
        .parse::<proc_macro2::TokenStream>()
        .map_err(|_| anyhow::anyhow!("cannot parse expanded configuration witness"))?;
    Ok(tokens.to_string())
}

// Some declarative macros leave a standalone semicolon or a block
// containing just that semicolon when a cfg removes its entire payload.
// Only recognize Rust statements in the original expansion. Neither
// literal text nor unexpanded macro arguments are statements.
pub(super) fn compare_expansion(original: &str, actual: &str, entries: bool, test: bool) -> Result<usize> {
    use syn::{
        Expr, Stmt,
        visit::{self, Visit},
    };
    let after = tokens(actual)?;
    if tokens(original)? == after {
        return Ok(0);
    }
    ensure!(entries, "attribute changes Rust expansion (test={test})");

    fn empty(s: &Stmt) -> bool {
        matches!(s,Stmt::Expr(Expr::Verbatim(t),Some(_)) if t.is_empty())
    }
    #[derive(Default)]
    struct Removable(Vec<Range<usize>>);
    impl Visit<'_> for Removable {
        fn visit_stmt(&mut self, s: &Stmt) {
            if empty(s)
                || matches!(s,Stmt::Expr(Expr::Block(b),Some(_)) if b.attrs.is_empty()&&b.label.is_none()&&b.block.stmts.len()==1&&empty(&b.block.stmts[0]))
            {
                self.0.push(s.span().byte_range());
            } else {
                visit::visit_stmt(self, s);
            }
        }
    }

    let mut sites = Removable::default();
    sites.visit_file(&syn::parse_file(original).context("checking original macro expansion")?);
    let mut text = original.to_owned();
    for range in sites.0.iter().rev() {
        let raw = text.get(range.clone()).context("invalid statement span")?;
        let chars = raw.chars().filter(|c| !c.is_whitespace()).collect::<String>();
        ensure!(matches!(chars.as_str(), ";" | "{;};"), "non-empty macro statement");
        text.replace_range(range.clone(), " ");
    }
    ensure!(!sites.0.is_empty() && tokens(&text)? == after, "attribute changes Rust expansion (test={test})");
    Ok(sites.0.len())
}

fn mask(text: &str) -> String {
    // Keep line!(), column!(), and the source coordinates of later calls.
    text.chars().map(|c| if c.is_ascii_whitespace() { c } else { ' ' }).collect()
}

fn apply_plan(src: &Path, plan: Plan) -> Result<(Vec<Value>, bool)> {
    let mut results = Vec::new();
    let mut retained = true;
    for (path, mut sites) in plan {
        let mut text = fs::read_to_string(&path)?;
        let mut end = text.len();
        sites.sort_by_key(|s| s.range.start);
        for Site { range, kind, selection } in sites.into_iter().rev() {
            ensure!(range.end <= end, "overlapping configuration edits");
            let raw = text.get(range.clone()).context("invalid configuration edit")?;
            results.push(json!({"file":path.strip_prefix(src)?,"byte":range.start,"end":range.end,"kind":kind,
                "source_sha256":crate::reports::digest_bytes(raw.as_bytes()),"required_cfg":selection}));
            end = range.start;
            let spaces = mask(raw);
            // A non-ASCII character can occupy several source bytes.
            // Defer that case to the ordinary position checks.
            retained &= raw.is_ascii()
                && raw.len() == spaces.len()
                && raw
                    .bytes()
                    .zip(spaces.bytes())
                    .all(|(a, b)| if a.is_ascii_whitespace() { a == b } else { b == b' ' });
            text.replace_range(range, &spaces);
        }
        fs::write(path, text)?;
    }
    Ok((results, retained))
}

pub(super) fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<Option<Value>> {
    let file = src.join("lib.rs");
    let header = locate(&fs::read_to_string(&file)?, id)?;
    let mut plan = disabled::plan(src, id, p, r)?;
    let named = header.is_some();
    let entries = !plan.is_empty();
    if let Some(range) = header {
        plan.entry(file).or_default().push(Site { range, kind: "Cargo crate name", selection: None });
    }
    if plan.is_empty() {
        return Ok(None);
    }
    let mut controls = Vec::with_capacity(2);
    for test in [false, true] {
        let expanded = r.expansion(id, p, src, test, false)?;
        let expanded = if named { without_header(expanded, id)? } else { expanded };
        let folded = entries.then(|| r.statement_mir(id, p, src, test, false)).transpose()?;
        controls.push((test, expanded, r.qualified_mir(id, p, src, test)?, folded));
    }
    let (edits, retained) = apply_plan(src, plan)?;
    let mut digests = Vec::with_capacity(2);
    let mut omitted = Vec::with_capacity(2);
    let mut renumbered = Vec::with_capacity(2);
    let mut levels = Vec::with_capacity(2);
    for (test, expanded, mir, folded) in controls {
        let actual = r.expansion(id, p, src, test, false)?;
        let removed = compare_expansion(&expanded, &actual, entries, test)?;
        omitted.push(removed);
        if removed == 0 {
            let after = r.qualified_mir(id, p, src, test)?;
            renumbered.push(
                crate::mir_labels::compare(&mir, &after)
                    .with_context(|| format!("attribute changes Rust MIR (test={test})"))?,
            );
            digests.push(r.mir_digest(id, p, src, test, &after)?);
            levels.push(0);
        } else {
            // Only parsed empty statements may have vanished. Keep every
            // other token and let rustc eliminate the resulting unit locals.
            let before = folded.context("missing empty statement witness")?;
            let after = r.statement_mir(id, p, src, test, false)?;
            renumbered.push(
                crate::mir_labels::compare(&before, &after)
                    .with_context(|| format!("inactive statement changes folded Rust MIR (test={test})"))?,
            );
            let stable = if test && after.contains("test::types::TestDesc {") {
                r.statement_mir(id, p, src, true, true)?
            } else {
                after
            };
            digests.push(crate::reports::digest_bytes(stable.as_bytes()));
            levels.push(1);
        }
    }
    Ok(Some(json!({"rule":"checked crate attributes","classification":"compatibility",
        "name":id,"edits":edits,"retained_coordinates":retained,"mir_opt_level":levels,"empty_statements":omitted,"renumbered_allocations":renumbered,"checked":["library","test"],"mir_sha256":digests})))
}
