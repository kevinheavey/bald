//! Review-only Rust consumer for a closed release configuration. Preserve
//! the signature and the surrounding library, including private helpers.
use super::*;
use std::ops::Range;
use syn::{FnArg, Item, ItemFn, Pat, Visibility, spanned::Spanned};

const MODULE: &str = "__rt_reviewed_calls";

#[derive(Default)]
pub(super) struct Replacement {
    bodies: Vec<(Range<usize>, String)>,
    caller: String,
}

impl Replacement {
    pub fn add(&mut self, f: &ItemFn, b: &signature::Binding) -> Result<()> {
        let mut names = Vec::new();
        for a in &f.sig.inputs {
            let FnArg::Typed(t) = a else { bail!("receiver in caller") };
            let Pat::Ident(i) = &*t.pat else { bail!("caller needs a named parameter") };
            ensure!(
                i.mutability.is_none() && i.by_ref.is_none() && i.subpat.is_none() && i.attrs.is_empty(),
                "expected a plain binding in caller"
            );
            names.push(i.ident.to_string());
        }
        let name = &f.sig.ident;
        let call = format!("{{ unsafe {{ crate::{MODULE}::{name}({}) }} }}", names.join(", "));
        self.bodies.push((f.block.brace_token.span.join().byte_range(), call));
        self.caller.push_str(&b.caller);
        Ok(())
    }
    fn replace(mut self, mut text: String) -> Result<String> {
        ensure!(!text.contains(MODULE), "generated caller module already in use");
        self.bodies.sort_by_key(|(span, _)| span.start);
        let mut end = text.len();
        for (span, mut call) in self.bodies.into_iter().rev() {
            let Some(body) = text.get(span.clone()) else { bail!("invalid caller span") };
            ensure!(span.end <= end && body.starts_with('{') && body.ends_with('}'), "unexpected caller span");
            end = span.start;
            call.extend(body.chars().filter(|c| *c == '\n'));
            text.replace_range(span, &call);
        }
        text.push_str(&format!(
            "\n// SAFETY: calls above require the reviewed, matching export image.\nmod {MODULE} {{\n{}\n}}\n",
            self.caller
        ));
        Ok(text)
    }
    pub fn check(self, dest: &Path, id: &str, p: &Package, resolver: &Resolver<'_>) -> Result<Value> {
        crate::script::check_locations(&p.src)?;
        let scratch = tempfile::tempdir()?;
        let owner = crate::resources::snapshot(p, &scratch.path().join("native"))?;
        let file = owner.src.join("lib.rs");
        let input = fs::read_to_string(&file)?;
        let before = resolver.owner_diagnostics(id, &owner)?;
        ensure!(before.is_empty(), "original Rust owner fails warning checks: {before:?}");
        let mut text = self.replace(input)?;
        fs::write(&file, &text)?;
        let diagnostics = resolver.owner_diagnostics(id, &owner)?;
        let expectations = expect_unused(&mut text, &file, &diagnostics)?;
        if !diagnostics.is_empty() {
            fs::write(&file, &text)?;
            let after = resolver.owner_diagnostics(id, &owner)?;
            ensure!(after.is_empty(), "generated Rust owner fails warning checks: {after:?}");
        }
        crate::resources::verify(&owner)?;
        let name = format!("{id}.rs");
        fs::write(dest.join(&name), &text)?;
        Ok(json!({"file":name,"sha256":reports::digest_bytes(text.as_bytes()),"expectations":expectations}))
    }
}

// A moved implementation may be the last user of a private helper or
// import. Keep it in the source rather than guessing about its other uses.
// Account for the precise newly unused items and make rustc reject a stale
// expectation. Never diminish an existing diagnostic or relax a crate lint.
fn expect_unused(text: &mut String, file: &Path, errors: &[Value]) -> Result<Vec<Value>> {
    if errors.is_empty() {
        return Ok(Vec::new());
    }
    let syntax = syn::parse_file(text)?;
    let mut items = BTreeSet::new();
    for error in errors {
        let code = error["code"]["code"].as_str().with_context(|| format!("unclassified owner error {error}"))?;
        ensure!(matches!(code, "dead_code" | "unused_imports"), "owner failed: {}", error["rendered"]);
        let mut count = 0;
        for site in
            error["spans"].as_array().context("missing diagnostic spans")?.iter().filter(|s| s["is_primary"] == true)
        {
            ensure!(
                site["file_name"] == file.to_str().context("non-UTF8 owner")? && site["expansion"].is_null(),
                "non-local diagnostic"
            );
            let start = usize::try_from(site["byte_start"].as_u64().context("missing start")?)?;
            let end = usize::try_from(site["byte_end"].as_u64().context("missing end")?)?;
            let item = syntax
                .items
                .iter()
                .find(|i| {
                    let span = i.span().byte_range();
                    span.start <= start && start < end && end <= span.end
                })
                .context("unrecognized unused item")?;
            match (code, item) {
                ("dead_code", Item::Fn(f))
                    if matches!(f.vis, Visibility::Inherited) && f.sig.ident.span().byte_range() == (start..end) =>
                {
                    super::super::plain(&f.attrs)?
                }
                ("unused_imports", Item::Use(u)) if matches!(u.vis, Visibility::Inherited) && u.attrs.is_empty() => (),
                _ => bail!("unexpected diagnostic after rewriting call: {}", error["rendered"]),
            }
            items.insert((item.span().byte_range().start, code));
            count += 1;
        }
        ensure!(count != 0, "missing primary location");
    }
    let mut report = Vec::new();
    for (offset, code) in items.into_iter().rev() {
        let attr = format!("#[expect({code}, reason = \"used by the exported implementation\")] ");
        text.insert_str(offset, &attr);
        report.push(json!({"lint":code,"byte":offset}));
    }
    Ok(report)
}
