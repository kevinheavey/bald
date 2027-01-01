//! A private grouped import may supply the nominal type solely for
//! references. Keep constructors, re-exports and any still-used import.
//! Require rustc's unused-import lint to change at this exact leaf.
use super::*;

struct Leaf {
    item: String,
    name: Range<usize>,
    erase: Range<usize>,
}

fn leaf(text: &str, alias: &str, name: &str) -> Result<Option<Leaf>> {
    let mut found = None;
    for item in syn::parse_file(text)?.items {
        let syn::Item::Use(u) = item else { continue };
        let syn::UseTree::Path(path) = &u.tree else { continue };
        let syn::UseTree::Group(group) = &*path.tree else { continue };
        if !u.attrs.is_empty()
            || !matches!(u.vis, syn::Visibility::Inherited)
            || path.ident != alias
            || group.items.len() < 2
        {
            continue;
        }
        let mut comma = None;
        for pair in group.items.pairs() {
            let next = pair.punct().map(|p| p.span().byte_range());
            if let syn::UseTree::Name(n) = pair.value()
                && n.ident == name
            {
                if found.is_some() {
                    return Ok(None);
                }
                let span = n.span().byte_range();
                let erase = if let Some(after) = &next {
                    span.start..after.end
                } else {
                    comma.context("missing import separator")?..span.end
                };
                let original = &text[erase.clone()];
                if !original.is_ascii() || original.contains('/') {
                    return Ok(None);
                }
                found = Some(Leaf { item: text[u.span().byte_range()].into(), name: span, erase });
            }
            comma = next.map(|c| c.start);
        }
    }
    Ok(found)
}

fn unused(diags: &[Value], path: &Path, name: &Range<usize>) -> bool {
    diags.iter().any(|diag| {
        diag["code"]["code"] == "unused_imports"
            && diag["spans"].as_array().is_some_and(|spans| {
                spans.iter().any(|s| {
                    s["is_primary"] == true
                        && s["expansion"].is_null()
                        && s["file_name"].as_str().is_some_and(|p| Path::new(p) == path)
                        && s["byte_start"] == name.start
                        && s["byte_end"] == name.end
                })
            })
    })
}

#[derive(Default)]
pub(super) struct Inventory {
    alias: String,
    name: String,
    tests: bool,
    original: BTreeMap<PathBuf, String>,
}

impl Inventory {
    pub(super) fn capture<'a>(
        paths: impl Iterator<Item = &'a PathBuf>,
        provider: &str,
        alias: Option<&str>,
        tests: bool,
        lint: impl Fn(bool) -> Result<Vec<Value>>,
    ) -> Result<Self> {
        let Some(alias) = alias else { return Ok(Self::default()) };
        let name = provider.rsplit("::").next().context("missing nominal name")?;
        let mut candidates = BTreeMap::new();
        for file in paths {
            if let Some(item) = leaf(&fs::read_to_string(file)?, alias, name)? {
                candidates.insert(file.clone(), item);
            }
        }
        for test in [false, true].into_iter().take(1 + usize::from(tests)) {
            if candidates.is_empty() {
                break;
            }
            let original = lint(test)?;
            candidates.retain(|file, item| !unused(&original, file, &item.name));
        }
        Ok(Self {
            alias: alias.into(),
            name: name.into(),
            tests,
            original: candidates.into_iter().map(|(file, item)| (file, item.item)).collect(),
        })
    }

    pub(super) fn clean(
        self,
        src: &Path,
        files: &mut [Value],
        lint: impl Fn(bool) -> Result<Vec<Value>>,
    ) -> Result<()> {
        let mut candidates = BTreeMap::new();
        for (i, row) in files.iter().enumerate() {
            let file = src.join(row["file"].as_str().context("missing byte edit file")?);
            let Some(original) = self.original.get(&file) else { continue };
            let text = fs::read_to_string(&file)?;
            if let Some(item) = leaf(&text, &self.alias, &self.name)?
                && original == &item.item
            {
                candidates.insert(file, (i, item, text));
            }
        }
        // One release-only audit builds library metadata first and then
        // rechecks the selected Cargo test targets in separate builds.
        for test in [false, true].into_iter().take(1 + usize::from(self.tests)) {
            if candidates.is_empty() {
                break;
            }
            let projected = lint(test)?;
            candidates.retain(|file, (_, item, _)| unused(&projected, file, &item.name));
        }
        for (file, (i, item, mut text)) in candidates {
            let original = &text[item.erase.clone()];
            files[i]["retired_import"] = json!({"offset":item.erase.start, "before":original});
            let blank: String = original.chars().map(|c| if c.is_ascii_whitespace() { c } else { ' ' }).collect();
            text.replace_range(item.erase, &blank);
            syn::parse_file(&text)?;
            files[i]["after"] = json!(digest_bytes(text.as_bytes()));
            fs::write(file, text)?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn plain_private_leaves_only() -> Result<()> {
        for s in [
            "pub use wire::{Packet, Bytes};",
            "pub(crate) use wire::{Packet, Bytes};",
            "#[cfg(test)] use wire::{Packet, Bytes};",
            "use crate::wire::{Packet, Bytes};",
            "use other::{Packet, Bytes};",
            "use wire::{Packet as P, Bytes};",
            "use wire::{Packet /* keep */, Bytes};",
            "use wire::{Packet};",
            "use wire::Packet;",
            "mod m{use wire::{Packet, Bytes};}",
        ] {
            assert!(leaf(s, "wire", "Packet")?.is_none(), "{s}");
        }
        for (s, erased) in [
            ("use ::wire::{Packet, Bytes};", "Packet,"),
            ("use wire::{Bytes, Packet};", ", Packet"),
            ("use wire::{A, Packet, B};", "Packet,"),
            ("use wire::{Bytes, Packet,};", "Packet,"),
        ] {
            let found = leaf(s, "wire", "Packet")?.unwrap();
            assert_eq!(&s[found.name], "Packet");
            assert_eq!(&s[found.erase], erased);
        }
        Ok(())
    }

    #[test]
    fn skip_existing_lints_and_different_test_resolutions() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let file = tmp.path().join("lib.rs");
        let source = "use wire::{Packet, Bytes};\npub fn run() {}\n";
        fs::write(&file, source)?;
        let span = leaf(source, "wire", "Packet")?.unwrap().name;
        let lint = json!({"code":{"code":"unused_imports"},"spans":[{"is_primary":true,"expansion":null,
            "file_name":file,"byte_start":span.start,"byte_end":span.end}]});
        for (old, projected) in [
            ([true, true], [true, true]),
            ([true, false], [true, true]),
            ([false, false], [false, true]),
            ([false, false], [true, false]),
        ] {
            let reports = |active: bool| Ok(if active { vec![lint.clone()] } else { vec![] });
            let prior = Inventory::capture([&file].into_iter(), "wire::Packet", Some("wire"), true, |test| {
                reports(old[usize::from(test)])
            })?;
            let mut files = [json!({"file":"lib.rs"})];
            prior.clean(tmp.path(), &mut files, |test| reports(projected[usize::from(test)]))?;
            assert_eq!(fs::read_to_string(&file)?, source);
            assert!(files[0].get("retired_import").is_none());
        }
        Ok(())
    }
}
