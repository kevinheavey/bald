//! Source edits tied to compiler locations. Reject overlapping edits and
//! record the exact before and after bytes through their digests.
use crate::reports::digest_bytes;
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    ops::Range,
    path::{Path, PathBuf},
};

#[derive(Debug)]
struct Edit {
    end: usize,
    replacement: String,
    key: String,
    role: &'static str,
}
#[derive(Default)]
pub(crate) struct Edits(BTreeMap<PathBuf, BTreeMap<usize, Edit>>);

impl Edits {
    // Keep original reads and private import leaves aligned with the
    // translated source without pairing a span which was itself edited.
    pub(crate) fn position(&self, src: &Path, file: &Path, mut span: Range<usize>) -> Result<Range<usize>> {
        let Some(changes) = self.0.get(file.strip_prefix(src)?) else { return Ok(span) };
        for (&start, change) in changes.range(..span.end).rev() {
            ensure!(change.end <= span.start, "compiler observation overlaps an edit");
            let adjust = |v: usize| v - (change.end - start) + change.replacement.len();
            span = adjust(span.start)..adjust(span.end);
        }
        Ok(span)
    }

    pub(crate) fn push(
        &mut self,
        src: &Path,
        file: &Path,
        range: Range<usize>,
        replacement: String,
        key: &str,
        role: &'static str,
    ) -> Result<()> {
        let relative = file.strip_prefix(src)?.to_owned();
        let edit = Edit { end: range.end, replacement, key: key.to_owned(), role };
        ensure!(
            range.start <= range.end && self.0.entry(relative).or_default().insert(range.start, edit).is_none(),
            "duplicate checked edit"
        );
        Ok(())
    }

    pub(crate) fn write(self, src: &Path) -> Result<Vec<Value>> {
        let mut edits = Vec::new();
        for (relative, items) in self.0 {
            let path = src.join(&relative);
            ensure!(
                !path.is_symlink() && path.canonicalize()?.starts_with(src.canonicalize()?),
                "source edit outside the staged library"
            );
            let mut text = fs::read_to_string(&path)?;
            let mut next = text.len();
            for (start, edit) in items.into_iter().rev() {
                ensure!(edit.end <= next, "overlapping source edits");
                let old = text.get(start..edit.end).context("invalid source edit span")?;
                edits.push(json!({"file":relative,"byte":start,"key":edit.key,"operation":edit.role,
                    "before_sha256":digest_bytes(old.as_bytes()),"after_sha256":digest_bytes(edit.replacement.as_bytes())}));
                text.replace_range(start..edit.end, &edit.replacement);
                next = start;
            }
            fs::write(path, text)?;
        }
        Ok(edits)
    }
}
