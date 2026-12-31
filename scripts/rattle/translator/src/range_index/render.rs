//! Render the borrowed SliceIndex trait only after the Rust checks finish.
//! Preserve the actual conversion and its methods. Its Rattle postcondition
//! establishes that get and index delegate with the original boundaries.
use super::{Selector, syntax};
use crate::reports::digest_bytes;
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    fs,
    ops::Range,
    path::{Path, PathBuf},
};
use syn::{ImplItem, Item, ItemImpl, spanned::Spanned};

const IMPORT: &str = "ghost { use Rattle.core.specs as selector_specs };\n";

type Edit = (Range<usize>, String);

pub(super) struct Module {
    file: PathBuf,
    digest: String,
    edits: Vec<Edit>,
    summary: Vec<Value>,
}

impl Module {
    pub(super) fn write(self, src: &Path) -> Result<Value> {
        let mut source = fs::read_to_string(&self.file)?;
        ensure!(digest_bytes(source.as_bytes()) == self.digest, "selector source changed after inspection");
        let out = self.file.with_extension("rt");
        ensure!(!out.try_exists()?, "selector module collision");
        let mut last = source.len();
        for (span, value) in self.edits.into_iter().rev() {
            ensure!(span.end <= last && source.get(span.clone()).is_some(), "overlapping selector edits");
            last = span.start;
            source.replace_range(span, &value);
        }
        source.insert_str(0, "#![dialect(Rust)]\n");
        fs::write(&out, &source)?;
        fs::remove_file(&self.file)?;
        Ok(json!({"file":out.strip_prefix(src)?,"before":self.digest,"after":digest_bytes(source.as_bytes()),
            "selectors":self.summary}))
    }
}

fn implementation(unit: &syn::File, at: usize) -> Result<&ItemImpl> {
    unit.items
        .iter()
        .find_map(|i| match i {
            Item::Impl(i) if i.impl_token.span.byte_range().start == at => Some(i),
            _ => None,
        })
        .context("selector impl must be at module level")
}

fn implementation_text(
    owner: &syn::Ident,
    method: &syn::Ident,
    bounds: &syntax::Endpoints,
    elem: &str,
    mutable: bool,
    attrs: &str,
) -> String {
    let spelling = if elem == "str" { "str".to_owned() } else { format!("[{elem}]") };
    let borrow = if mutable { "mut " } else { "" };
    let reference = format!("&'a {borrow}{spelling}");
    let space = if elem == "str" { "str" } else { "slice" };
    let state = if mutable { "old" } else { "now" };
    let range = format!("span.{} span.{}", bounds.start, bounds.end);
    let (picks, kept) = if mutable {
        (
            format!("selector_specs.slice.LendsBetween argument {range} result"),
            "\n    ghost is_kept = { selector_specs.slice.IsKept };",
        )
    } else {
        (format!("result.now ≡ selector_specs.{space}.between argument.now {range}"), "")
    };
    format!(
        "impl<'a> ::core::slice::SliceIndex<{reference}> for {owner} {{
    type Output = {reference};
    ghost fits = {{ λ span argument. selector_specs.{space}.IsRange argument.{state} {range} }};
    ghost picks = {{ λ span argument result. {picks} }};{kept}

    {attrs}fn get(self, slice: {reference}) -> ::core::option::Option<{reference}> {{
        ::core::slice::SliceIndex::get(self.{method}(), slice)
    }}

    {attrs}fn index(self, slice: {reference}) -> {reference} {{
        ::core::slice::SliceIndex::index(self.{method}(), slice)
    }}
}}"
    )
}

fn family(text: &str, unit: &syn::File, selector: &Selector, edits: &mut Vec<Edit>) -> Result<Value> {
    let owner = unit
        .items
        .iter()
        .find_map(|i| match i {
            Item::Struct(s) if s.ident.span().byte_range().start == selector.definition => Some(s),
            _ => None,
        })
        .context("expected a selector struct at module scope")?;
    ensure!(
        owner.generics.lt_token.is_none() && owner.fields.len() == 2,
        "selector must have two unconditional fields"
    );
    let (item, convert) = unit
        .items
        .iter()
        .filter_map(|i| if let Item::Impl(i) = i { Some(i) } else { None })
        .flat_map(|item| item.items.iter().map(move |m| (item, m)))
        .find_map(|(item, m)| match m {
            ImplItem::Fn(f) if f.sig.ident.span().byte_range().start == selector.method => Some((item, f)),
            _ => None,
        })
        .context("missing selector conversion")?;
    ensure!(
        item.trait_.is_none()
            && item.attrs.is_empty()
            && item.generics.lt_token.is_none()
            && item.generics.where_clause.is_none()
            && convert.sig.ident == selector.name,
        "nonstandard selector implementation"
    );
    let from = selector.from.map(|pos| implementation(unit, pos)).transpose()?;
    let bounds = syntax::conversion(convert, from)?;
    let start = &bounds.start;
    let end = &bounds.end;
    for name in [start, end] {
        ensure!(
            start != end
                && !name.starts_with("r#")
                && name.is_ascii()
                && owner.fields.iter().any(|f| f.ident.as_ref().is_some_and(|field| field == name)),
            "range endpoints must select two different fields of the selector"
        );
    }
    if let Some(i) = from {
        let pos = i.brace_token.span.open().byte_range().end;
        edits.push((
            pos..pos,
            format!(
                "\n    ghost from_gives = {{ λ span range. range.start ≡ span.{start} × range.end ≡ span.{end} }};"
            ),
        ));
    }
    let pos = convert.block.brace_token.span.open().byte_range().start;
    edits.push((pos..pos,format!(
        "\n        ensures {{ result.start ≡ self.now.{start} }}\n        ensures {{ result.end ≡ self.now.{end} }}\n    ")));
    let mut bodies = vec![];
    for index in &selector.indices {
        let i = implementation(unit, index.position)?;
        let attrs = syntax::wrapper(text, i, index.mutable, &convert.sig.ident)?;
        let value =
            implementation_text(&owner.ident, &convert.sig.ident, &bounds, &index.element, index.mutable, &attrs);
        edits.push((i.span().byte_range(), value));
        bodies.push(json!({"element":index.element,"mutable":index.mutable,"byte":index.position}));
    }
    Ok(json!({"method":selector.name,"conversion":if from.is_some() {"From"} else {"fields"},
        "start":start,"end":end,"implementations":bodies}))
}

pub(super) fn prepare(file: &Path, families: &[(&str, &Selector)]) -> Result<Module> {
    let text = fs::read_to_string(file)?;
    let unit = syn::parse_file(&text)?;
    if unit.shebang.is_some()
        || text.starts_with('\u{feff}')
        || text.contains("selector_specs")
        || file.extension().is_none_or(|s| s != "rs")
        || file.with_extension("rt").try_exists()?
    {
        bail!("unsupported selector module or name collision");
    }
    let mut edits = vec![];
    let mut summary = vec![];
    for (path, s) in families {
        let mut info = family(&text, &unit, s, &mut edits).with_context(|| format!("selector {path}"))?;
        info["type"] = json!(path);
        summary.push(info);
    }
    edits.sort_by_key(|e| e.0.start);
    let first = edits.first_mut().context("empty selector module")?;
    // Put the ghost import before a complete item. Never insert it in an
    // impl, or between an item's outer attributes and its declaration.
    let at = unit.items.first().context("missing selector items")?.span().byte_range().start;
    ensure!(at <= first.0.start, "bad selector source order");
    edits.insert(0, (at..at, IMPORT.into()));
    Ok(Module { file: file.into(), edits, digest: digest_bytes(text.as_bytes()), summary })
}
