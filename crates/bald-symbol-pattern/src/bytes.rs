//! Byte-preserving symbol policy, including names outside UTF-8.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BytePattern {
    bytes: Box<[u8]>,
    wildcard: bool,
}
impl BytePattern {
    pub fn new(bytes: Vec<u8>) -> Self {
        let wildcard = bald_llvm_glob::has_wildcards(&bytes);
        Self { bytes: bytes.into_boxed_slice(), wildcard }
    }
    /// Compile and validate LLVM symbol-list syntax once at ingestion. Exact
    /// identities keep their bytes, including literal backslashes.
    pub fn parse(bytes: Vec<u8>) -> Result<Self, &'static str> {
        Ok(Self::new(bald_llvm_glob::normalize(&bytes)?.unwrap_or(bytes)))
    }
    pub fn into_bytes(self) -> Vec<u8> {
        self.bytes.into_vec()
    }
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }
    /// Match an ingested LLVM policy without rescanning its wildcard syntax.
    #[inline(always)]
    pub fn matches(&self, name: &[u8]) -> bool {
        if self.wildcard { crate::matches_wildcard_bytes(&self.bytes, name) } else { self.bytes.as_ref() == name }
    }
    pub fn bytes(&self) -> impl Iterator<Item = u8> + '_ {
        self.bytes.iter().copied()
    }
}
impl From<&str> for BytePattern {
    fn from(value: &str) -> Self {
        Self::new(value.as_bytes().to_vec())
    }
}
impl From<String> for BytePattern {
    fn from(value: String) -> Self {
        Self::new(value.into_bytes())
    }
}
impl std::fmt::Display for BytePattern {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        String::from_utf8_lossy(&self.bytes).fmt(f)
    }
}
impl AsRef<[u8]> for BytePattern {
    fn as_ref(&self) -> &[u8] {
        self.as_bytes()
    }
}

/// A borrowed index for one phase's repeated symbol-list lookups. Small lists
/// keep their allocation-free linear path; large exact lists need one hash probe.
pub struct PatternSet<'a> {
    small: Option<&'a [BytePattern]>,
    exact: rustc_hash::FxHashSet<&'a [u8]>,
    globs: Vec<&'a BytePattern>,
    indexed: Option<GlobIndex<'a>>,
}

/// Many wildcards, by a literal run each needs: only those whose run a name
/// holds are matched against it.
struct GlobIndex<'a> {
    runs: aho_corasick::AhoCorasick,
    globs: Vec<Vec<&'a BytePattern>>,
}
impl<'a> GlobIndex<'a> {
    /// Fewer wildcards than this are quicker to try in turn.
    const MIN: usize = 32;

    /// Takes the wildcards with a run long enough to tell names apart.
    fn take(patterns: &mut Vec<&'a BytePattern>) -> Option<Self> {
        if patterns.len() < Self::MIN {
            return None;
        }
        let mut at = rustc_hash::FxHashMap::default();
        let mut runs = Vec::new();
        let mut globs: Vec<Vec<&BytePattern>> = Vec::new();
        for pattern in patterns.iter().copied() {
            let run = literal_run(pattern.as_bytes());
            if run.len() >= 3 {
                let index = *at.entry(run).or_insert_with(|| {
                    runs.push(run);
                    globs.push(Vec::new());
                    globs.len() - 1
                });
                globs[index].push(pattern);
            }
        }
        // The search numbers the places where runs end before all others,
        // swapping each with the first other place, and then follows the swaps.
        // Where most runs start with another run, as `_a1`, `_a10` and `_a100`,
        // there are few others and each swap moves a place moved before: that
        // took the square of the runs. A first run of as many places, which no
        // wildcard has, keeps the swaps apart.
        let spare;
        if runs.len() > 100 && runs.iter().filter(|run| at.contains_key(&run[..run.len() - 1])).count() * 2 > runs.len()
        {
            spare = [runs[0], &vec![0; runs.len()]].concat();
            runs.insert(0, &spare);
            globs.insert(0, Vec::new());
        }
        let runs = aho_corasick::AhoCorasick::new(runs).ok()?;
        patterns.retain(|pattern| literal_run(pattern.as_bytes()).len() < 3);
        Some(Self { runs, globs })
    }

    fn matches(&self, name: &[u8]) -> bool {
        // A run can recur in the name: try its wildcards once.
        let mut tried = Vec::new();
        self.runs.find_overlapping_iter(name).any(|found| {
            let run = found.pattern().as_usize();
            if tried.contains(&run) {
                return false;
            }
            tried.push(run);
            self.globs[run].iter().any(|pattern| pattern.matches(name))
        })
    }
}

/// The longest run of plain bytes before a wildcard's first class or escape.
/// Any name it matches holds that run.
fn literal_run(pattern: &[u8]) -> &[u8] {
    let end = pattern.iter().position(|byte| matches!(byte, b'[' | b'\\')).unwrap_or(pattern.len());
    let run = pattern[..end].split(|byte| matches!(byte, b'*' | b'?')).max_by_key(|run| run.len()).unwrap_or_default();
    // The table of a short list takes the square of a run of one byte repeated.
    &run[..run.len().min(256)]
}
impl<'a> PatternSet<'a> {
    pub fn new(patterns: &'a [BytePattern]) -> Self {
        if patterns.len() <= 8 {
            return Self { small: Some(patterns), exact: Default::default(), globs: Vec::new(), indexed: None };
        }
        let mut exact = rustc_hash::FxHashSet::default();
        let mut globs = Vec::new();
        for pattern in patterns {
            if pattern.wildcard {
                globs.push(pattern);
            } else {
                exact.insert(pattern.as_bytes());
            }
        }
        let indexed = GlobIndex::take(&mut globs);
        Self { small: None, exact, globs, indexed }
    }
    #[inline]
    pub fn matches(&self, name: &[u8]) -> bool {
        if let Some(patterns) = self.small {
            return patterns.iter().any(|pattern| pattern.matches(name));
        }
        self.exact.contains(name)
            || self.globs.iter().any(|pattern| pattern.matches(name))
            || self.indexed.as_ref().is_some_and(|globs| globs.matches(name))
    }
}

/// LLVM StringRef list padding: ASCII whitespace, including vertical tab.
pub fn trim_list_space(mut bytes: &[u8]) -> &[u8] {
    let space = |byte: &u8| byte.is_ascii_whitespace() || *byte == 0x0b;
    while bytes.first().is_some_and(space) {
        bytes = &bytes[1..];
    }
    while bytes.last().is_some_and(space) {
        bytes = &bytes[..bytes.len() - 1];
    }
    bytes
}
