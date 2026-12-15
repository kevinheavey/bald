//! Anonymous executable scripts only filter the export set. They never
//! introduce a version node, new name, or provider.
use bald_validate_elf::{ReadError, Symbol};
use bald_validate_invocation::Invocation;
use object::elf;
use std::collections::BTreeSet;

struct Surface<'a> {
    names: BTreeSet<&'a [u8]>,
    prefixes: BTreeSet<&'a [u8]>,
}

impl<'a> Surface<'a> {
    fn parse(source: &'a [u8]) -> Result<Self, ReadError> {
        let bad = || ReadError::Unsupported("expected an anonymous executable export list with local: *;".into());
        let text = str::from_utf8(source).map_err(|_| bad())?;
        // Require separators around the braces and scope labels. Only a
        // terminal star is a wildcard. Reject unrecognized syntax in full.
        let mut words =
            text.lines().flat_map(|line| line.split_once('#').map_or(line, |(code, _)| code).split_ascii_whitespace());
        if words.next() != Some("{") || words.next() != Some("global:") {
            return Err(bad());
        }
        let mut names = BTreeSet::new();
        let mut prefixes = BTreeSet::new();
        loop {
            let word = words.next().ok_or_else(bad)?;
            if word == "local:" {
                break;
            }
            let pattern = word.strip_suffix(';').ok_or_else(bad)?;
            let (name, set) = match pattern.strip_suffix('*') {
                Some(prefix) => (prefix, &mut prefixes),
                None => (pattern, &mut names),
            };
            if name.is_empty()
                || !name.bytes().all(|c| c == b'_' || c.is_ascii_alphanumeric())
                || !set.insert(name.as_bytes())
            {
                return Err(bad());
            }
        }
        if names.is_empty() && prefixes.is_empty() || !words.eq(["*;", "};"]) {
            return Err(bad());
        }
        Ok(Self { names, prefixes })
    }

    fn public(&self, name: &[u8]) -> bool {
        self.names.contains(name) || self.prefixes.iter().any(|p| name.starts_with(p))
    }
}

/// Determine private definitions independently of the output symbol table.
/// Explicitly hidden winners retain their original visibility.
pub fn private<'a>(
    cmd: Option<&Invocation>,
    winners: impl Iterator<Item = (usize, Symbol<'a>)>,
) -> Result<Vec<&'a [u8]>, ReadError> {
    let Some((_, script)) = cmd.filter(|c| !c.shared).and_then(|c| c.version_script.as_ref()) else {
        return Ok(Vec::new());
    };
    let surface = Surface::parse(script)?;
    let mut locals = Vec::new();
    for (_, s) in winners {
        if s.vis == elf::STV_HIDDEN || surface.public(s.name) {
            continue;
        }
        if s.vis != elf::STV_DEFAULT || s.name.contains(&b'@') {
            return Err(ReadError::Unsupported("non-default executable script definition".into()));
        }
        locals.push(s.name);
    }
    Ok(locals)
}

#[cfg(test)]
mod tests {
    use super::Surface;

    #[test]
    fn export_list_requires_one_complete_scope() {
        let list = Surface::parse(b"{ global: a; # note\n pub_*; local: *; };").unwrap();
        assert!(list.public(b"a") && list.public(b"pub_") && list.public(b"pub_fn"));
        assert!(!list.public(b"aa") && !list.public(b"xpub_fn"));
        for bad in [
            "V { global: a; local: *; };",
            "{ global: p*x; local: *; };",
            "{ global: *; local: *; };",
            "{ global: foo; local: name; };",
            "{ global: foo; local: *; }; X",
            "{ global: foo; };",
        ] {
            assert!(Surface::parse(bad.as_bytes()).is_err(), "{bad}");
        }
    }
}
