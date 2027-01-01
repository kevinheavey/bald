//! An import used only to find the original constant may become unused.
//! Match rustc's private trait use and its subsequent unused-import lint,
//! including the test-only, single expansion of a local declarative macro.
//! Recheck both modes with the original lint levels after editing.
use super::*;

type Site = (PathBuf, usize, usize);

pub(super) struct Original {
    site: Site,
    statement: Range<usize>,
    owner: String,
    used: bool,
}

impl Original {
    pub(super) fn parse(src: &Path, owner: &str, locations: [&str; 4], status: &str) -> Result<Self> {
        let [a, b, c, d] = locations;
        let (path, left) = at(src, a)?;
        let (end_path, right) = at(src, b)?;
        let (p, start) = at(src, c)?;
        let (q, end) = at(src, d)?;
        let used =
            status == "used" && path == end_path && path == p && p == q && left <= start && start < end && end <= right;
        Ok(Self { site: (path, start, end), statement: left..right, owner: owner.into(), used })
    }

    fn deletion(&self, text: &str) -> Result<Range<usize>> {
        let source = text.get(self.statement.clone()).context("missing private integer import")?;
        let item = syn::parse_str::<syn::ItemUse>(source)?;
        ensure!(
            matches!(item.vis, syn::Visibility::Inherited)
                && item.attrs.is_empty()
                && !source.contains("/*")
                && !source.contains("//"),
            "expected a plain private integer import"
        );
        let (_, start, end) = self.site;
        let prefix = &text[self.statement.start..start];
        let suffix = &text[end..self.statement.end];
        let name = &text[start..end];
        let path = syn::parse_str::<syn::Path>(name)?;
        ensure!(
            path.segments.last().is_some_and(|s| self.owner.ends_with(&format!("::{}", s.ident)))
                && path.segments.iter().all(|s| s.arguments.is_empty()),
            "unexpected integer trait import"
        );
        if prefix.trim() == "use" && suffix.trim() == ";" {
            // An attribute on the statement must not move to the next item.
            ensure!(!text[..self.statement.start].trim_end().ends_with(']'), "attributed integer import");
            return Ok(self.statement.clone());
        }
        if let Some(before) = prefix.trim_end().strip_suffix(',') {
            return Ok(self.statement.start + before.len()..end);
        }
        if let Some(after) = suffix.trim_start().strip_prefix(',') {
            return Ok(start..self.statement.end - after.len());
        }
        bail!("unsupported grouped integer trait import")
    }
}

#[derive(Default)]
pub(super) struct Inventory(BTreeMap<Site, (Original, [bool; 2])>);

impl Inventory {
    pub(super) fn add(&mut self, src: &Path, mode: usize, mut original: Original, edits: &Edits) -> Result<()> {
        let (file, start, end) = &mut original.site;
        original.statement = edits.position(src, file, original.statement)?;
        let span = edits.position(src, file, *start..*end)?;
        (*start, *end) = (span.start, span.end);
        let used = original.used;
        let (entry, seen) = self.0.entry(original.site.clone()).or_insert((original, [false; 2]));
        entry.used &= used && !seen[mode];
        seen[mode] = true;
        Ok(())
    }

    pub(super) fn clean(&self, src: &Path, diagnostics: impl Fn(bool) -> Result<Vec<Value>>) -> Result<Vec<Value>> {
        let mut pending: BTreeMap<_, _> = self.0.iter().filter(|(_, (item, _))| item.used).collect();
        for mode in 0..2 {
            if !pending.values().any(|(_, seen)| seen[mode]) {
                continue;
            }
            let mut unused = BTreeSet::new();
            for diag in diagnostics(mode == 1)? {
                for s in diag["spans"].as_array().context("invalid unused-import diagnostic")? {
                    if s["is_primary"] == true {
                        let path = PathBuf::from(s["file_name"].as_str().context("missing import path")?);
                        let pos = |k: &str| s[k].as_u64().context("invalid import location").map(|n| n as usize);
                        unused.insert((path, pos("byte_start")?, pos("byte_end")?));
                    }
                }
            }
            pending.retain(|k, (_, seen)| !seen[mode] || unused.contains(*k));
        }
        let mut edits = Edits::default();
        for ((file, _, _), (item, _)) in pending {
            let text = fs::read_to_string(file)?;
            let span = item.deletion(&text)?;
            let blank = text.as_bytes()[span.clone()]
                .iter()
                .map(|b| match *b {
                    b'\n' => '\n',
                    b'\r' => '\r',
                    _ => ' ',
                })
                .collect();
            edits.push(src, file, span, blank, &item.owner, "retired private import")?;
        }
        edits.write(src)
    }
}
