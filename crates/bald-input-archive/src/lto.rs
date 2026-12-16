//! Compiler module IDs are independent of archive diagnostic names.
use crate::HeaderOffset;
use std::borrow::Cow;

/// Native ports keep a member's literal display spelling.
pub struct LiteralName<'a>(pub &'a str);
/// Ports using parse_archive_with_unique_names explicitly request this encoding.
pub struct EncodedName<'a>(pub &'a str);

#[derive(Clone, Copy)]
pub enum Port {
    Gnu,
    Elf,
    Macho,
}

/// Ordinary member names are literal, even when they resemble a unique
/// archive spelling. Only the archive loader supplies the physical offset.
///
/// ```compile_fail,E0308
/// use bald_input_archive::lto::{LiteralName, encoded_llvm_name};
/// encoded_llvm_name(LiteralName("lib.a(at 7:x.o)"));
/// ```
pub fn parts(LiteralName(name): LiteralName<'_>, archive_len: usize) -> Option<(&str, &str, HeaderOffset)> {
    let native = bald_input_origin::native::get(name)?;
    let member = native.lto_parts(name)?;
    (member.archive.len() == archive_len && archive_len != 0).then_some((
        member.archive,
        member.member,
        HeaderOffset(member.physical_offset),
    ))
}

/// Only ports that requested unique archive names use this encoding.
fn encoded_parts(EncodedName(name): EncodedName<'_>, archive_len: usize) -> Option<(&str, &str, u64)> {
    let archive = name.get(..archive_len)?;
    let rest = name.get(archive_len..)?.strip_prefix("(at ")?.strip_suffix(')')?;
    let (offset, member) = rest.split_once(':')?;
    Some((archive, member, offset.parse().ok()?))
}

pub fn display(archive: &str, member: &str) -> String {
    format!("{archive}({member})")
}

/// Format a member identified by the archive walk.
///
/// ```compile_fail,E0308
/// use bald_input_archive::lto::{Port, format};
/// let _ = format("lib.a", "unit.o", 7, Port::Macho);
/// ```
#[inline]
pub fn format(archive: &str, member: &str, offset: HeaderOffset, port: Port) -> String {
    format_at(archive, member, offset.get() as u64, port)
}

fn format_at(archive: &str, member: &str, offset: u64, port: Port) -> String {
    let member = member.rsplit(['/', '\\']).next().unwrap_or(member);
    match port {
        Port::Gnu => display(archive, member),
        Port::Elf => format!("{archive}({member} at {offset})"),
        Port::Macho => format!("{archive}({member}){offset}"),
    }
}

/// Translate a unique archive name into LLVM's `member at offset` spelling.
pub fn encoded_llvm_name(EncodedName(name): EncodedName<'_>) -> Cow<'_, str> {
    let (prefix, suffix) = crate::display_name_parts(name);
    if !suffix.is_empty()
        && let Some((archive, member, offset)) = encoded_parts(EncodedName(name), prefix.len() - 1)
    {
        return Cow::Owned(format_at(archive, member, offset, Port::Elf));
    }
    Cow::Borrowed(name)
}

/// Backend files must never acquire a directory inside the member parentheses.
/// Original names remain on the units for provenance and archive exclusions.
pub fn module_name(
    name: &str,
    archive_name_len: u32,
    offset: Option<std::num::NonZeroU64>,
    lld: bool,
) -> std::borrow::Cow<'_, str> {
    let prefix = archive_name_len as usize;
    if prefix == 0 {
        return std::borrow::Cow::Borrowed(name);
    }
    let Some(member) =
        name.get(prefix..).and_then(|tail| tail.strip_prefix('(')).and_then(|tail| tail.strip_suffix(')'))
    else {
        return std::borrow::Cow::Borrowed(name);
    };
    if lld && let Some(offset) = offset {
        return std::borrow::Cow::Owned(format_at(&name[..prefix], member, offset.get(), Port::Elf));
    }
    let basename = member.rsplit(['/', '\\']).next().unwrap_or(member);
    if basename == member {
        return std::borrow::Cow::Borrowed(name);
    }
    std::borrow::Cow::Owned(format!("{}({basename})", &name[..prefix]))
}

#[cfg(test)]
mod tests {
    use super::{EncodedName, LiteralName, Port, display, encoded_parts, format_at, parts};
    #[test]
    fn physical_identity_does_not_change_diagnostic_member_paths() {
        let archive = "lib(at 7:old).a";
        let name = format!("{archive}(at 88:dir/日本(at 9:x).o)");
        assert!(parts(LiteralName(&name), archive.len()).is_none());
        let (path, member, offset) = encoded_parts(EncodedName(&name), archive.len()).unwrap();
        assert_eq!(display(path, member), "lib(at 7:old).a(dir/日本(at 9:x).o)");
        assert_eq!(format_at(path, member, offset, Port::Elf), "lib(at 7:old).a(日本(at 9:x).o at 88)");
        assert_eq!(format_at(path, member, offset, Port::Macho), "lib(at 7:old).a(日本(at 9:x).o)88");
    }
}
