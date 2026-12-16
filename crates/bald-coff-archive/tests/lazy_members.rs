use bald_coff_archive::{Archive, Member};
use bald_test_support_codecs::fixtures::archive_member;

/// An archive with a COFF first linker member indexing `one` and `two`,
/// defined by two members that share the name `dup.o`, and `solo.o`.
fn archive() -> (Vec<u8>, [u64; 3]) {
    let symbols: [&[u8]; 2] = [b"one", b"two"];
    let mut index = vec![0; 4 + 4 * symbols.len()];
    index[..4].copy_from_slice(&(symbols.len() as u32).to_be_bytes());
    for name in symbols {
        index.extend_from_slice(name);
        index.push(0);
    }
    let mut bytes = b"!<arch>\n".to_vec();
    let index_body = bytes.len() + 60;
    archive_member(&mut bytes, "/", &index);
    let mut offsets = [0; 3];
    for (at, (name, body)) in
        [("dup.o/", b"first"), ("dup.o/", b"other"), ("solo.o/", b"third")].into_iter().enumerate()
    {
        offsets[at] = bytes.len() as u64;
        archive_member(&mut bytes, name, body);
    }
    for (slot, offset) in offsets[..2].iter().enumerate() {
        let at = index_body + 4 + 4 * slot;
        bytes[at..at + 4].copy_from_slice(&(*offset as u32).to_be_bytes());
    }
    (bytes, offsets)
}

#[test]
fn index_only_parsing_reads_each_member_with_its_own_name() {
    let (bytes, offsets) = archive();
    let (index, sorted, members) = bald_test_support_par::par(|par| Archive::parse_index(par, &bytes)).unwrap();
    assert_eq!(index, vec![(b"one".as_slice(), offsets[0]), (b"two".as_slice(), offsets[1])]);
    assert!(!sorted.by_name());
    assert!(members.all().is_none(), "members are read as asked for");
    for (offset, body) in offsets.into_iter().zip([b"first", b"other", b"third"]) {
        let (member, name) = members.get(offset).unwrap();
        assert!(matches!(member, Member::Coff(read) if read == body.as_slice()));
        // Each member keeps its own name, shared or not, as lld names it.
        assert_eq!(name, if offset == offsets[2] { "solo.o" } else { "dup.o" });
    }
    // Offsets that are not a member header, or name the index itself, read nothing.
    assert!(members.get(offsets[0] + 1).is_none());
    assert!(members.get(8).is_none());
    assert!(members.get(bytes.len() as u64).is_none());
}

#[test]
fn a_walked_archive_still_leaves_shared_names_empty() {
    let (bytes, offsets) = archive();
    let archive = bald_test_support_par::par(|par| Archive::parse(par, &bytes)).unwrap();
    let names: Vec<&str> = archive.names.iter().map(|name| name.as_ref()).collect();
    assert_eq!(names, ["", "", "", "solo.o"]);
    assert_eq!(archive.members.iter().map(|(at, _)| *at).skip(1).collect::<Vec<_>>(), offsets);
}

#[test]
fn missing_walked_name_is_distinct_from_a_shared_name() {
    let (bytes, offsets) = archive();
    let mut archive = bald_test_support_par::par(|par| Archive::parse(par, &bytes)).unwrap();
    archive.names.pop();
    let members = bald_coff_archive::Members::walked(archive.members, archive.names);
    assert_eq!(members.get(offsets[1]).unwrap().1, "");
    assert!(members.get(offsets[2]).is_none());
}

/// A thin archive stores its symbol indexes inline, an ARM64X library's EC
/// index among them; only members live in their own files.
#[test]
fn thin_archive_keeps_its_ec_symbol_index_inline() {
    let mut index = 1u32.to_be_bytes().to_vec();
    index.extend_from_slice(&[0; 4]);
    index.extend_from_slice(b"one\0");
    let mut bytes = b"!<thin>\n".to_vec();
    let slot = bytes.len() + 60 + 4;
    archive_member(&mut bytes, "/", &index);
    let mut ec = 1u32.to_le_bytes().to_vec();
    ec.extend_from_slice(&1u16.to_le_bytes());
    ec.extend_from_slice(b"#one\0\0");
    archive_member(&mut bytes, "/<ECSYMBOLS>/", &ec);
    archive_member(&mut bytes, "//", b"member.obj/\n");
    let member = bytes.len() as u32;
    bytes[slot..slot + 4].copy_from_slice(&member.to_be_bytes());
    // A thin member's header gives its file's size and stores no bytes.
    let header = format!("{:<16}{:<12}{:<6}{:<6}{:<8}{:<10}`\n", "/0", 0, 0, 0, 0, 1234);
    bytes.extend_from_slice(header.as_bytes());
    let archive = bald_test_support_par::par(|par| Archive::parse(par, &bytes)).unwrap();
    let thin: Vec<_> = archive
        .members
        .iter()
        .filter_map(|(at, member)| match member {
            Member::Thin(path) => Some((*at, path.to_path_buf())),
            Member::Coff(_) | Member::Import(_) | Member::Meta => None,
        })
        .collect();
    assert_eq!(thin, [(u64::from(member), std::path::PathBuf::from("member.obj"))]);
}
