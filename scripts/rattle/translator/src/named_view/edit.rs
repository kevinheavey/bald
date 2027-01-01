//! Keep an inverse map to the original Rust spans. New methods live at
//! the end of the module and carry their own definition checks.
use super::*;
use std::ops::Range;
use syn::spanned::Spanned;

#[derive(Clone)]
struct Edit {
    range: Range<usize>,
    replacement: String,
}

pub(super) struct Plan<'a> {
    pub text: &'a str,
    edits: Vec<Edit>,
    pub generated: String,
    pub forwards: BTreeMap<String, usize>,
    pub projections: BTreeMap<usize, String>,
    pub identities: BTreeSet<usize>,
    pub borrows: BTreeSet<usize>,
    pub constructor: Option<usize>,
    pub adapter: String,
    pub module: String,
}

impl<'a> Plan<'a> {
    pub fn new(text: &'a str, module: String) -> Self {
        Self {
            text,
            edits: Vec::new(),
            generated: String::new(),
            forwards: BTreeMap::new(),
            projections: BTreeMap::new(),
            identities: BTreeSet::new(),
            borrows: BTreeSet::new(),
            constructor: None,
            adapter: String::new(),
            module,
        }
    }
    pub fn snippet(&self, token: &impl Spanned) -> Result<&'a str> {
        self.text.get(token.span().byte_range()).context("invalid view source")
    }
    pub fn replace(&mut self, range: Range<usize>, replacement: impl Into<String>) {
        self.edits.push(Edit { range, replacement: replacement.into() })
    }
    pub fn insert(&mut self, at: usize, text: impl Into<String>) {
        self.replace(at..at, text)
    }
    pub fn finish(&mut self) -> Result<(String, Vec<Value>)> {
        self.edits.sort_by_key(|e| (e.range.start, e.range.end));
        let mut next = 0;
        let mut result = String::new();
        let mut evidence = vec![];
        for e in &self.edits {
            let r = &e.range;
            result.push_str(self.text.get(next..r.start).context("overlapping view edits")?);
            let before = self.text.get(r.clone()).context("invalid rewritten view range")?;
            ensure!(!before.contains("/*") && !before.contains("//"), "comment inside view edit");
            result.push_str(&e.replacement);
            evidence.push(json!({"byte":r.start,"before":before,"after":e.replacement}));
            next = r.end;
        }
        result.push_str(&self.text[next..]);
        result.push_str(&self.generated);
        syn::parse_file(&result)?;
        Ok((result, evidence))
    }
    pub fn construction(&self, pos: usize, old: usize) -> Result<bool> {
        let mut src = 0;
        let mut dest = 0;
        for e in &self.edits {
            dest += e.range.start - src;
            if e.range.contains(&old) {
                return Ok(pos == dest && e.replacement.starts_with("Self { "));
            }
            dest += e.replacement.len();
            src = e.range.end;
        }
        bail!("no constructor replacement")
    }
    pub fn original(&self, pos: usize) -> Result<usize> {
        let mut src = 0;
        let mut dest = 0;
        for e in &self.edits {
            let unchanged = e.range.start - src;
            if pos < dest + unchanged {
                return Ok(src + pos - dest);
            }
            dest += unchanged + e.replacement.len();
            ensure!(pos >= dest, "observation inside a replacement at {pos}");
            src = e.range.end;
        }
        Ok(src + pos - dest)
    }
}
