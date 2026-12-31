//! Some libraries deny unused imports. Require a new rustc error naming
//! exactly the declaration of a view we omitted. Never relax the lint,
//! and check that the edit does not affect resolution in either mode.
use super::*;
use crate::{graph::Package, resolve::Resolver};
use syn::UseTree;

fn declaration(stream: TokenStream, range: &Range<usize>) -> Result<syn::ItemUse> {
    let tokens = stream.into_iter().collect::<Vec<_>>();
    for token in &tokens {
        if let TokenTree::Group(g) = token {
            let span = g.span().byte_range();
            if span.start < range.start && span.end > range.end {
                return declaration(g.stream(), range);
            }
        }
    }
    let mut start =
        tokens.iter().position(|t| t.span().byte_range().start == range.start).context("missing import start")?;
    let end = tokens.iter().position(|t| t.span().byte_range().end == range.end).context("missing import end")?;
    while start >= 2
        && matches!(&tokens[start-2], TokenTree::Punct(p) if p.as_char()=='#')
        && matches!(&tokens[start-1], TokenTree::Group(g) if g.delimiter()==Delimiter::Bracket)
    {
        start -= 2;
    }
    let item =
        syn::parse2::<syn::ItemUse>(tokens.get(start..=end).context("invalid import")?.iter().cloned().collect())?;
    ensure!(item.attrs.iter().all(|attr| attr.path().is_ident("cfg")), "unsupported import attributes");
    Ok(item)
}

fn edit(text: &str, outer: &Range<usize>, primary: &Range<usize>) -> Result<Range<usize>> {
    let tokens = text.parse().map_err(|_| anyhow::anyhow!("cannot tokenize import"))?;
    let item = declaration(tokens, outer)?;
    let mut tree = &item.tree;
    while let UseTree::Path(p) = tree {
        tree = &p.tree
    }
    match tree {
        UseTree::Name(name) if *primary == item.tree.span().byte_range() || *primary == name.span().byte_range() => {
            Ok(item.span().byte_range())
        }
        UseTree::Group(g) if g.items.len() > 1 && g.items.iter().all(|i| matches!(i, UseTree::Name(_))) => {
            let index =
                g.items.iter().position(|i| i.span().byte_range() == *primary).context("expected one unused member")?;
            if let Some(comma) = g.items.pairs().nth(index).and_then(|p| p.punct().copied()) {
                Ok(primary.start..comma.span.byte_range().end)
            } else {
                let comma =
                    g.items.pairs().nth(index - 1).and_then(|p| p.punct().copied()).context("missing separator")?;
                Ok(comma.span.byte_range().start..primary.end)
            }
        }
        _ => bail!("expected a single unused import"),
    }
}

fn resolve(span: &Value, rows: &[Row], removed: &BTreeSet<String>, from: &Path, source: &Path) -> Result<Cut> {
    let path = source.join(Path::new(span["file_name"].as_str().context("missing import path")?).strip_prefix(from)?);
    ensure!(path.canonicalize()?.starts_with(source.canonicalize()?), "view import outside source");
    let primary = usize::try_from(span["byte_start"].as_u64().context("missing start")?)?
        ..usize::try_from(span["byte_end"].as_u64().context("missing end")?)?;
    let mut matching = rows.iter().filter_map(|row| {
        let (file, lo) = location(&row.lo)?;
        let (end, hi) = location(&row.hi)?;
        (row.kind == "other"
            && row.identity.starts_with("view_use(")
            && file == end
            && path == Path::new(file)
            && lo <= primary.start
            && primary.end <= hi)
            .then_some((row, lo..hi))
    });
    let (row, range) = matching.next().context("missing import declaration")?;
    ensure!(matching.next().is_none() && removed.contains(&row.identity), "ambiguous or unrelated import");
    ensure!(rows.iter().filter(|s| s.lo == row.lo && s.hi == row.hi).count() == 1, "shared import declaration");
    let range = edit(&fs::read_to_string(&path)?, &range, &primary)?;
    Ok(Cut { path, range, owners: vec![], reason: views::IMPORT })
}

pub(super) fn required(
    unit: &str,
    p: &Package,
    r: &Resolver<'_>,
    rows: &[Row],
    cuts: &[Cut],
    removed: &BTreeSet<String>,
) -> Result<Vec<Cut>> {
    r.check_lints(unit, p, &p.src, false)?;
    let tmp = tempfile::tempdir()?;
    let snapshot = crate::resources::snapshot(p, &tmp.path().join("trial"))?;
    let src = &snapshot.src;
    apply_cuts(p, src, cuts)?;
    let mut imports = vec![];
    for d in r.library_errors(unit, p, src, false)? {
        ensure!(d["code"]["code"] == "unused_imports", "view still required: {}", d["message"]);
        for s in d["spans"].as_array().context("missing diagnostic")?.iter().filter(|s| s["is_primary"] == true) {
            let c = resolve(s, rows, removed, src, &p.src)?;
            ensure!(
                !cuts
                    .iter()
                    .chain(&imports)
                    .any(|v| v.path == c.path && c.range.start < v.range.end && v.range.start < c.range.end),
                "overlapping import edit"
            );
            imports.push(c);
        }
    }
    if !imports.is_empty() {
        let mir = |test| r.qualified_mir(unit, p, src, test);
        let before = mir(false)?;
        let (tests, _) = crate::test_scope::TestScope::inspect(unit, p, r, || mir(true))?;
        let tests = tests.context("missing inputs to check unused view imports")?;
        let mut all = cuts.to_vec();
        all.extend(imports.iter().cloned());
        apply_cuts(p, src, &all)?;
        ensure!(before == mir(false)? && tests == mir(true)?, "import removal changed a retained body");
    }
    r.check_lints(unit, p, src, false)?;
    let (checked, _) = crate::test_scope::TestScope::inspect(unit, p, r, || {
        r.check_lints(unit, p, src, true).map(|()| String::new())
    })?;
    ensure!(checked.is_some(), "missing test inputs for the omitted impl");
    Ok(imports)
}
#[test]
fn only_the_reported_leaf_of_a_resolved_import() -> Result<()> {
    let remove = |text: &str, leaf: &str| -> Result<String> {
        let i = text.find("pub use").unwrap();
        let j = text.find(';').unwrap() + 1;
        let a = text.find(leaf).unwrap();
        let r = edit(text, &(i..j), &(a..a + leaf.len()))?;
        let mut reduced = text.to_owned();
        reduced.replace_range(r, "");
        Ok(reduced)
    };
    let text = "macro_rules! root {()=>{#[cfg(unix)] pub use std::ffi::OsStr;}}";
    assert_eq!(remove(text, "std::ffi::OsStr")?, "macro_rules! root {()=>{}}");
    for group in ["OsStr,Owned", "Owned,OsStr", "Owned,OsStr,"] {
        let item = format!("pub use std::ffi::{{{group}}};");
        let reduced = remove(&item, "OsStr")?;
        assert!(reduced.contains("Owned") && !reduced.contains("OsStr"));
        syn::parse_str::<syn::ItemUse>(&reduced)?;
    }
    for item in [
        "pub use std::ffi::OsStr as Name;",
        "pub use std::ffi::{nested::OsStr,Other};",
        "#[macro_use] pub use std::ffi::OsStr;",
        "pub use std::ffi::{OsStr,Other as Alias};",
    ] {
        assert!(remove(item, "OsStr").is_err());
    }
    Ok(())
}
