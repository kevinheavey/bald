//! Which of many file selectors may name a file, by literal text each needs.

use crate::FilePattern;
use bald_input_origin::Source;
use bald_symbol_pattern::Pattern;
use rustc_hash::FxHashMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Key {
    /// Literal bytes in the name of every file a selector takes, or in that of its archive.
    Text([u8; 4]),
    /// A registration the selector is bound to.
    Buffer((usize, usize)),
}

/// Selectors by what they need of a file. A generated script can have a rule
/// for each of thousands of files.
#[derive(Clone, Debug)]
pub struct FileIndex<T> {
    by_key: FxHashMap<Key, Vec<T>>,
    len: usize,
}

impl<T: Copy + Ord> FileIndex<T> {
    /// Files each of `selectors`, but for the second result: those that any file may have to try.
    pub fn new<'a>(selectors: impl Iterator<Item = (&'a FilePattern, T)> + Clone) -> (Self, Vec<T>) {
        let mut holders = FxHashMap::<Key, u32>::default();
        for (selector, _) in selectors.clone() {
            each_text(selector, |key| *holders.entry(key).or_default() += 1);
        }
        let (mut index, mut rest) = (Self { by_key: FxHashMap::default(), len: 0 }, Vec::new());
        for (selector, at) in selectors {
            if let Some(buffers) = registrations(selector) {
                buffers.iter().for_each(|&buffer| index.by_key.entry(Key::Buffer(buffer)).or_default().push(at));
                index.len += 1;
                continue;
            }
            let mut rarest = None;
            each_text(selector, |key| {
                let count = holders[&key];
                if rarest.is_none_or(|(least, _)| count < least) {
                    rarest = Some((count, key));
                }
            });
            match rarest {
                Some((_, key)) => {
                    index.by_key.entry(key).or_default().push(at);
                    index.len += 1;
                }
                None => rest.push(at),
            }
        }
        (index, rest)
    }

    /// How many selectors it holds.
    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// In order, all those that name `file` and some that do not.
    pub fn candidates(&self, file: Source<'_>) -> Vec<T> {
        let mut keys = vec![Key::Buffer(file.buffer_key())];
        let mut add = |archive: &[u8], member: Option<&[u8]>| {
            for name in [Some(archive), member].into_iter().flatten() {
                keys.extend(name.array_windows::<4>().map(|&text| Key::Text(text)));
            }
        };
        // The two spellings differ for a thin archive's members.
        file.with_gnu_selector_parts(&mut add);
        file.with_native_parts(&mut add);
        keys.sort_unstable();
        keys.dedup();
        let mut found: Vec<_> = keys.iter().filter_map(|key| self.by_key.get(key)).flatten().copied().collect();
        found.sort_unstable();
        found
    }
}

fn registrations(selector: &FilePattern) -> Option<&[(usize, usize)]> {
    match selector {
        FilePattern::Registered(registered) => Some(&registered.1),
        FilePattern::Scoped(scoped) => registrations(&scoped.0),
        FilePattern::Name(_) | FilePattern::Lld(_) | FilePattern::Archive(_) => None,
    }
}

/// Every four-byte window of the runs that a match holds as they are, each in one name.
fn each_text(selector: &FilePattern, mut visit: impl FnMut(Key)) {
    match selector {
        FilePattern::Name(pattern) => pattern_text(pattern, &mut visit),
        FilePattern::Lld(pattern) => pattern_text(pattern.pattern(), &mut visit),
        FilePattern::Archive(halves) => {
            pattern_text(&halves.0, &mut visit);
            pattern_text(&halves.1, &mut visit);
        }
        FilePattern::Scoped(scoped) => each_text(&scoped.0, visit),
        FilePattern::Registered(_) => {}
    }
}

fn pattern_text(pattern: &Pattern, visit: &mut impl FnMut(Key)) {
    let text = match pattern {
        Pattern::Raw(raw) => raw.bytes.as_slice(),
        Pattern::Any => return,
        Pattern::Exact(_)
        | Pattern::Prefix(_)
        | Pattern::Suffix(_)
        | Pattern::StarGlob(_)
        | Pattern::Glob(_)
        | Pattern::LlvmGlob(_) => pattern.text().as_bytes(),
    };
    // A class or an escape ends the search: what follows it may not be
    // literal text. LLD matches an archive and its member with a colon between.
    let literal = text.iter().position(|byte| matches!(byte, b'[' | b'\\')).unwrap_or(text.len());
    for run in text[..literal].split(|byte| matches!(byte, b'*' | b'?' | b':')) {
        run.array_windows::<4>().for_each(|&text| visit(Key::Text(text)));
    }
}
