//! Compiler module IDs are independent of archive diagnostic names.
use std::borrow::Cow;

#[derive(Clone, Copy)]
pub enum Port {
    Gnu,
    Elf,
    Macho,
}

/// Ordinary member names are literal, even when they resemble a unique
/// archive spelling. Only the archive loader supplies the physical offset.
pub fn parts(name: &str, archive_len: usize) -> Option<(&str, &str, u64)> {
    let native = bald_input_origin::native::get(name)?;
    let member = native.lto_parts(name)?;
    (member.archive.len() == archive_len && archive_len != 0).then_some((
        member.archive,
        member.member,
        member.physical_offset as u64,
    ))
}

/// Only ports that requested unique archive names use this encoding.
fn encoded_parts(name: &str, archive_len: usize) -> Option<(&str, &str, u64)> {
    let archive = name.get(..archive_len)?;
    let rest = name.get(archive_len..)?.strip_prefix("(at ")?.strip_suffix(')')?;
    let (offset, member) = rest.split_once(':')?;
    Some((archive, member, offset.parse().ok()?))
}

pub fn display(archive: &str, member: &str) -> String {
    format!("{archive}({member})")
}

pub fn format(archive: &str, member: &str, offset: u64, port: Port) -> String {
    let member = member.rsplit(['/', '\\']).next().unwrap_or(member);
    match port {
        Port::Gnu => display(archive, member),
        Port::Elf => format!("{archive}({member} at {offset})"),
        Port::Macho => format!("{archive}({member}){offset}"),
    }
}

/// Translate a unique archive name into LLVM's `member at offset` spelling.
pub fn encoded_llvm_name(name: &str) -> Cow<'_, str> {
    let (prefix, suffix) = crate::display_name_parts(name);
    if !suffix.is_empty()
        && let Some((archive, member, offset)) = encoded_parts(name, prefix.len() - 1)
    {
        return Cow::Owned(format(archive, member, offset, Port::Elf));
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
        return std::borrow::Cow::Owned(format(&name[..prefix], member, offset.get(), Port::Elf));
    }
    let basename = member.rsplit(['/', '\\']).next().unwrap_or(member);
    if basename == member {
        return std::borrow::Cow::Borrowed(name);
    }
    std::borrow::Cow::Owned(format!("{}({basename})", &name[..prefix]))
}

#[cfg(test)]
mod tests {
    use super::{Port, display, encoded_parts, format, parts};
    #[test]
    fn physical_identity_does_not_change_diagnostic_member_paths() {
        let archive = "lib(at 7:old).a";
        let name = format!("{archive}(at 88:dir/日本(at 9:x).o)");
        assert!(parts(&name, archive.len()).is_none());
        let (path, member, offset) = encoded_parts(&name, archive.len()).unwrap();
        assert_eq!(display(path, member), "lib(at 7:old).a(dir/日本(at 9:x).o)");
        assert_eq!(format(path, member, offset, Port::Elf), "lib(at 7:old).a(日本(at 9:x).o at 88)");
        assert_eq!(format(path, member, offset, Port::Macho), "lib(at 7:old).a(日本(at 9:x).o)88");
    }
}
