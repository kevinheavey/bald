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
fn offsets_are_those_of_a_whole_read() {
    let (bytes, _) = archive();
    let (whole, offsets) = (Archive::parse_serial(&bytes).unwrap(), Archive::parse_offsets(&bytes).unwrap());
    let at = |archive: &Archive<'_>| archive.members.iter().map(|&(at, _)| at).collect::<Vec<_>>();
    assert_eq!(at(&whole), at(&offsets));
    let indexed = |archive: &Archive<'_>| archive.index.iter().map(|&(_, at)| at).collect::<Vec<_>>();
    assert_eq!(indexed(&whole), indexed(&offsets));
    assert!(offsets.index.iter().all(|(name, _)| name.is_empty()) && offsets.names.iter().all(|name| name.is_empty()));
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

#[test]
fn a_long_index_reads_the_same_in_parallel() {
    // Names of one to a few hundred bytes, some longer than a chunk.
    let names: Vec<Vec<u8>> = (0..60_000usize)
        .map(|i| [format!("n{i}").as_bytes(), &vec![b'x'; if i % 9_000 == 7 { 300_000 } else { i * 7 % 40 }]].concat())
        .collect();
    let strings: Vec<u8> = names.iter().flat_map(|name| name.iter().copied().chain([0])).collect();
    let index = |count: usize, strings: &[u8]| {
        let mut body = (count as u32).to_be_bytes().to_vec();
        (0..count).for_each(|i| body.extend_from_slice(&(i as u32 * 2).to_be_bytes()));
        body.extend_from_slice(strings);
        let mut bytes = b"!<arch>\n".to_vec();
        archive_member(&mut bytes, "/", &body);
        bytes
    };
    let read = |bytes: &[u8]| {
        bald_test_support_par::par(|par| Archive::parse_index(par, bytes).map(|(index, ..)| index.len()))
    };
    let bytes = index(names.len(), &strings);
    let (found, ..) = bald_test_support_par::par(|par| Archive::parse_index(par, &bytes)).unwrap();
    assert!(found.iter().map(|&(name, _)| name).eq(names.iter().map(Vec::as_slice)));
    assert!(found.iter().enumerate().all(|(i, &(_, offset))| offset == i as u64 * 2));
    // Names after the last one counted are not read; missing ones are errors.
    assert_eq!(read(&index(names.len() - 9, &strings)).unwrap(), names.len() - 9);
    assert!(read(&index(names.len() + 1, &strings)).is_err());
    assert!(read(&index(names.len(), &[&[0], &strings[..]].concat())).is_err());
}
