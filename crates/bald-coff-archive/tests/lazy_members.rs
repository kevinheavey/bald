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
