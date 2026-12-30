#![forbid(unsafe_code)]

//! Where the members of an archive are, and their names.
//!
//! Each header's size gives the next header's place, so finding the members
//! is serial. The walk reads little else. `member` does the rest for one
//! member, which can run on any thread.

use bald_ar::{ARCHIVE_MAGIC, Header, HeaderError, align2, decimal_field, gnu_member_name, member_body, next_member};

/// What is wrong with the entry at some header.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    /// Its header is incomplete.
    Truncated,
    /// Its header doesn't end as headers do.
    Trailer,
    Size,
    Name,
    /// The contents of a symbol index or name table reach past the end.
    Body,
    /// The contents of a member do.
    MemberBody,
    Overflow,
}

/// The entries of an archive, in order.
#[derive(Default)]
pub struct Walk<'a> {
    /// The header of each member, and the size in it.
    pub members: Vec<(usize, usize)>,
    /// The same for symbol indexes.
    pub indexes: Vec<(usize, usize)>,
    /// The names that don't fit into headers.
    pub long_names: &'a [u8],
}

/// Find the entries of `data`. Only some tools take the name of a symbol
/// index in the header itself (`short_index`), instead of after it.
/// Otherwise where the fault is, which one, and the long names before it.
pub fn walk(data: &[u8], thin: bool, short_index: bool) -> Result<Walk<'_>, (usize, Fault, &[u8])> {
    let mut found = Walk::default();
    let mut at = ARCHIVE_MAGIC.len();
    loop {
        match step(data, at, thin, short_index, &mut found) {
            Ok(Some(next)) => at = next,
            Ok(None) => return Ok(found),
            Err(fault) => return Err((at, fault, found.long_names)),
        }
    }
}

/// Add the entry at `at`, and return the next one's place.
#[inline(always)]
fn step<'a>(
    data: &'a [u8],
    at: usize,
    thin: bool,
    short_index: bool,
    found: &mut Walk<'a>,
) -> Result<Option<usize>, Fault> {
    let header = match Header::at(data, at) {
        Ok(header) => header,
        // The end, also where the last alignment byte is missing. Any
        // remaining byte belongs to a header, even if incomplete.
        Err(HeaderError::Truncated) if at >= data.len() => return Ok(None),
        Err(HeaderError::Truncated) => return Err(Fault::Truncated),
        Err(HeaderError::InvalidTrailer) => return Err(Fault::Trailer),
    };
    let size = decimal_field(header.size_field()).ok_or(Fault::Size)?;
    let field = header.name_field();
    let start = header.body_start();
    // Indexes and long names have their contents here, even in thin archives.
    if field.starts_with(b"// ") {
        found.long_names = member_body(data, start, size).ok_or(Fault::Body)?;
    } else if is_index(data, at, field, (start, size), short_index) {
        member_body(data, start, size).ok_or(Fault::Body)?;
        found.indexes.push((at, size));
    } else {
        found.members.push((at, size));
        if thin {
            return align2(start).ok_or(Fault::Overflow).map(Some);
        }
        member_body(data, start, size).ok_or(Fault::MemberBody)?;
    }
    next_member(start, size).ok_or(Fault::Overflow).map(Some)
}

/// Whether the entry at `at` is a symbol index. A BSD one comes first, and
/// has the name that a member could have, so only these count.
#[inline(always)]
fn is_index(data: &[u8], at: usize, field: &[u8], (start, size): (usize, usize), short_index: bool) -> bool {
    if field.starts_with(b"/ ") || field.starts_with(b"/SYM64/") {
        return true;
    }
    if at != ARCHIVE_MAGIC.len() {
        return false;
    }
    if let Some(length) = field.strip_prefix(b"#1/").and_then(decimal_field) {
        return length <= size && member_body(data, start, length).is_some_and(|raw| is_index_name(before_zero(raw)));
    }
    short_index
        && (field.starts_with(b"__.SYMDEF       ")
            || field.starts_with(b"__.SYMDEF/      ")
            || field.starts_with(b"__.SYMDEF SORTED"))
}

fn is_index_name(name: &[u8]) -> bool {
    matches!(name, b"__.SYMDEF" | b"__.SYMDEF SORTED" | b"__.SYMDEF_64" | b"__.SYMDEF_64 SORTED")
}

fn before_zero(bytes: &[u8]) -> &[u8] {
    let end = bytes.iter().position(|&byte| byte == 0).unwrap_or(bytes.len());
    &bytes[..end]
}

/// What a member's entry says.
pub struct Member<'a> {
    pub name: &'a [u8],
    /// Where its contents are, or would be in a regular archive.
    pub start: usize,
    pub size: usize,
}

/// Read the entry that `walk` has found at `offset`, with `size` in its
/// header.
///
/// BSD tools (`ar` of macOS) write a name that doesn't fit in front of the
/// contents, padded with zeros, and count it in the size.
#[inline]
pub fn member<'a>(
    data: &'a [u8],
    (offset, size): (usize, usize),
    long_names: &'a [u8],
) -> Result<Member<'a>, Fault> {
    let field = &data[offset..offset + 16];
    let start = offset.checked_add(60).ok_or(Fault::Overflow)?;
    let Some(length) = field.strip_prefix(b"#1/").and_then(decimal_field) else {
        let name = gnu_member_name(field, long_names).ok_or(Fault::Name)?;
        return Ok(Member { name, start, size });
    };
    let raw = member_body(data, start, length.min(size)).ok_or(Fault::Body)?;
    let start = start.checked_add(length).ok_or(Fault::Overflow)?;
    Ok(Member { name: before_zero(raw), start, size: size.saturating_sub(length) })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn archive(entries: &[(&str, &[u8])]) -> Vec<u8> {
        let mut bytes = ARCHIVE_MAGIC.to_vec();
        for (name, data) in entries {
            bytes.extend(format!("{name:<16}{:<32}{:<10}`\n", "", data.len()).bytes());
            bytes.extend(*data);
            if data.len() % 2 != 0 {
                bytes.push(b'\n');
            }
        }
        bytes
    }

    fn members(data: &[u8], short_index: bool) -> Vec<(String, String)> {
        let found = walk(data, false, short_index).ok().unwrap();
        (found.members.iter())
            .map(|&place| {
                let member = member(data, place, found.long_names).unwrap();
                let contents = &data[member.start..member.start + member.size];
                (String::from_utf8_lossy(member.name).into(), String::from_utf8_lossy(contents).into())
            })
            .collect()
    }

    fn named(names: &[(&str, &str)]) -> Vec<(String, String)> {
        names.iter().map(|&(name, data)| (name.into(), data.into())).collect()
    }

    #[test]
    fn names_of_both_kinds() {
        let data = archive(&[
            ("/", b"index"),
            ("//", b"a long name.o/\nanother.o/\n"),
            ("a.o/", b"a"),
            ("/15", b"bc"),
            ("#1/8", b"bsd.o\0\0\0def"),
        ]);
        assert_eq!(members(&data, false), named(&[("a.o", "a"), ("another.o", "bc"), ("bsd.o", "def")]));
    }

    /// Only the first entry can be a BSD index, and only under its exact name.
    #[test]
    fn a_member_named_like_an_index() {
        let data = archive(&[("#1/16", b"__.SYMDEF SORTEDindex"), ("#1/12", b"__.SYMDEF.o\0abc")]);
        assert_eq!(members(&data, false), named(&[("__.SYMDEF.o", "abc")]));
        let data = archive(&[("#1/12", b"__.SYMDEF.o\0abc")]);
        assert_eq!(members(&data, false), named(&[("__.SYMDEF.o", "abc")]));
        let data = archive(&[("__.SYMDEF", b"index"), ("a.o", b"a")]);
        assert_eq!(members(&data, true), named(&[("a.o", "a")]));
        assert_eq!(members(&data, false).len(), 2);
    }

    #[test]
    fn faults_say_where_they_are() {
        let data = archive(&[("a.o/", b"ab"), ("b.o/", b"cd")]);
        let fault = |data: &[u8]| walk(data, false, false).err().map(|(at, fault, _)| (at, fault));
        assert_eq!(fault(&data), None);
        assert_eq!(fault(&data[..data.len() - 1]), Some((70, Fault::MemberBody)));
        assert_eq!(fault(&data[..100]), Some((70, Fault::Truncated)));
        let mut broken = data.clone();
        broken[70 + 48] = b'x';
        assert_eq!(fault(&broken), Some((70, Fault::Size)));
        broken[70 + 58] = b'x';
        assert_eq!(fault(&broken), Some((70, Fault::Trailer)));
    }
}
