//! Remove a complete private import only if it became unused in both
//! configurations. Imports in nested modules and blocks have their own
//! scopes. Keep their order, spelling and original lint reports.
use crate::{graph::Package, resolve::Resolver};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    ops::Range,
    path::{Path, PathBuf},
};
use syn::{spanned::Spanned, visit::Visit};

type Hints = BTreeMap<PathBuf, BTreeSet<(usize, usize)>>;
fn hints(files: &BTreeSet<PathBuf>, spans: Vec<Value>) -> Result<Hints> {
    let mut found = Hints::new();
    for span in spans {
        let path = PathBuf::from(span["file_name"].as_str().context("missing import file")?);
        if !files.contains(&path) {
            continue;
        }
        let start = usize::try_from(span["byte_start"].as_u64().context("missing import start")?)?;
        let end = usize::try_from(span["byte_end"].as_u64().context("missing import end")?)?;
        found.entry(path).or_default().insert((start, end));
    }
    Ok(found)
}

#[derive(Default)]
struct Declarations(Vec<(Range<usize>, bool)>);
impl<'a> Visit<'a> for Declarations {
    fn visit_item_use(&mut self, item: &'a syn::ItemUse) {
        let private = item.attrs.is_empty() && matches!(item.vis, syn::Visibility::Inherited);
        self.0.push((item.span().byte_range(), private));
    }
}
impl Declarations {
    fn parse(text: &str) -> Result<Self> {
        let mut uses = Self::default();
        uses.visit_file(&syn::parse_file(text)?);
        Ok(uses)
    }
    fn spellings<'a>(&self, text: &'a str) -> Result<Vec<(&'a str, bool)>> {
        self.0
            .iter()
            .map(|(r, eligible)| Ok((text.get(r.clone()).context("invalid import span")?, *eligible)))
            .collect()
    }
}

pub struct Inventory {
    files: BTreeSet<PathBuf>,
    source: BTreeMap<PathBuf, String>,
    appended: BTreeMap<PathBuf, String>,
    library: Hints,
    tests: Hints,
}
impl Inventory {
    pub fn capture(files: BTreeSet<PathBuf>, id: &str, p: &Package, src: &Path, r: &Resolver<'_>) -> Result<Self> {
        Self::capture_with(files, |test| r.unused_imports(id, p, src, test))
    }

    pub(crate) fn capture_with(files: BTreeSet<PathBuf>, lint: impl Fn(bool) -> Result<Vec<Value>>) -> Result<Self> {
        let imports = |test| -> Result<_> {
            if files.is_empty() {
                return Ok(Hints::new());
            }
            hints(&files, lint(test)?)
        };
        let source = files.iter().map(|f| Ok((f.clone(), fs::read_to_string(f)?))).collect::<Result<_>>()?;
        Ok(Self { library: imports(false)?, tests: imports(true)?, files, source, appended: BTreeMap::new() })
    }

    fn unused(&self, path: &Path, range: &Range<usize>, test: bool) -> bool {
        let hints = if test { &self.tests } else { &self.library };
        hints.get(path).is_some_and(|spans| {
            spans.iter().any(|&(start, end)| {
                start == range.start
                    && range.end <= end
                    && self.source[path].get(range.end..end).is_some_and(|tail| tail.trim().is_empty())
            })
        })
    }

    // A fixed-width rewrite can append an implementation at the end of
    // a module. Type-check and lint the whole source, but never
    // pair the added helper's imports with imports in the original text.
    pub fn append(&mut self, path: &Path, helper: &str) -> Result<()> {
        use std::io::Write;
        ensure!(!helper.is_empty() && helper.starts_with('\n'), "expected a separate generated item");
        fs::OpenOptions::new().append(true).open(path)?.write_all(helper.as_bytes())?;
        self.appended.entry(path.to_owned()).or_default().push_str(helper);
        Ok(())
    }

    pub fn clean(self, id: &str, p: &Package, src: &Path, r: &Resolver<'_>) -> Result<Vec<Value>> {
        let now = Self::capture(self.files.clone(), id, p, src, r)?;
        self.clean_against(src, now)
    }
    pub(crate) fn clean_against(self, src: &Path, now: Self) -> Result<Vec<Value>> {
        ensure!(self.files == now.files, "unexpected import inventory");
        let mut removed = vec![];
        for path in now.library.keys().rev() {
            if !now.tests.contains_key(path) {
                continue;
            }
            let prior = &self.source[path];
            let current = &now.source[path];
            if prior == current {
                continue;
            }
            let old = Declarations::parse(prior)?;
            let new = if let Some(helper) = self.appended.get(path) {
                let prefix = current.strip_suffix(helper).context("generated helper changed during import cleanup")?;
                ensure!(prefix.len() == prior.len(), "helper changed original coordinates");
                let decls = Declarations::parse(prefix)?;
                ensure!(old.0 == decls.0, "helper changed original import spans");
                decls
            } else {
                Declarations::parse(current)?
            };
            // A helper can introduce its own imports. Never associate one
            // of those with an old declaration or delete an existing lint.
            if old.spellings(prior)? != new.spellings(current)? {
                continue;
            }
            let mut changed = None;
            for ((before, _), (range, private)) in old.0.iter().zip(&new.0).rev() {
                if !private
                    || self.unused(path, before, false)
                    || self.unused(path, before, true)
                    || !now.unused(path, range, false)
                    || !now.unused(path, range, true)
                {
                    continue;
                }
                let import = &current[range.clone()];
                // Replacing a multibyte character with spaces can move a
                // later column!() even when byte offsets stay identical.
                ensure!(import.is_ascii(), "cannot blank a non-ASCII import without changing columns");
                removed.push(json!({"file":path.strip_prefix(src)?,"offset":range.start,"before":import}));
                let blank = String::from_utf8(
                    import.bytes().map(|c| if c.is_ascii_whitespace() { c } else { b' ' }).collect(),
                )?;
                changed.get_or_insert_with(|| current.clone()).replace_range(range.clone(), &blank);
            }
            if let Some(text) = changed {
                fs::write(path, text)?;
            }
        }
        Ok(removed)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::Graph;

    #[test]
    fn only_newly_unused_whole_private_imports_in_the_same_scope() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let src = dir.path().join("src");
        fs::create_dir(&src)?;
        let path = src.join("lib.rs");
        let p = Package { src: src.clone(), edition: "2024".into(), ..Default::default() };
        let g = Graph::new();
        let resolver = Resolver::new(&g)?;
        let code = r#"
pub mod nested {
    use core::ptr::NonNull;
    pub fn f(x: NonNull<u8>) {
        use core::ptr::NonNull;
        let _z = NonNull::<u8>::dangling();
        let _ = x;
    }
    pub fn g() {
        use core::ptr::NonNull;
    }
}
pub fn other() {
    use core::ptr::NonNull;
    #[cfg(test)]
    let _keep = NonNull::<u8>::dangling();
    let _z = NonNull::<u8>::dangling();
}
pub fn public() {
    pub use core::ptr::NonNull;
    let _z = NonNull::<u8>::dangling();
}
pub fn attributed() {
    #[allow(unused_imports)]
    use core::ptr::NonNull;
    let _z = NonNull::<u8>::dangling();
}
pub fn grouped() {
    use core::ptr::{NonNull, null};
    let _z = NonNull::<u8>::dangling();
    let _ = null::<u8>();
}
"#;
        let updated = code.replace("let _z = NonNull::<u8>::dangling();", "let _z = 0;");
        for insert in [false, true] {
            fs::write(&path, code)?;
            let inventory = Inventory::capture(BTreeSet::from([path.clone()]), "nested", &p, &src, &resolver)?;
            let prefix = if insert { "use core::cmp::min;\n" } else { "" };
            let original = format!("{prefix}{updated}");
            fs::write(&path, &original)?;
            let report = inventory.clean("nested", &p, &src, &resolver)?;
            let mut expected = original.clone();
            if insert {
                assert!(report.is_empty());
            } else {
                let target = "use core::ptr::NonNull;";
                let start = original.match_indices(target).nth(1).unwrap().0;
                assert_eq!(report.len(), 1);
                assert_eq!(report[0]["offset"], start);
                expected.replace_range(start..start + target.len(), &" ".repeat(target.len()));
            }
            assert_eq!(fs::read_to_string(&path)?, expected);
        }
        Ok(())
    }
}
