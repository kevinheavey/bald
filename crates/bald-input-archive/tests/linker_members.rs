use bald_input_archive::parse_archive_at_path_with_stats;
use bald_input_load::InputContext;
use bald_input_storage::LinkStorage;
use std::path::Path;

fn member(archive: &mut Vec<u8>, name: &str, bytes: &[u8]) {
    archive.extend_from_slice(format!("{name:<16}{:<12}{:<6}{:<6}{:<8}{:<10}`\n", 0, 0, 0, 0, bytes.len()).as_bytes());
    archive.extend_from_slice(bytes);
    if !bytes.len().is_multiple_of(2) {
        archive.push(b'\n');
    }
}

#[test]
fn first_linker_member_owns_the_gnu_index() {
    for wide in [false, true] {
        let mut index = Vec::new();
        let width = if wide { 8 } else { 4 };
        let index_size = width * 2 + 8;
        let offset = 8 + 60 + index_size + 60 + 22;
        let mut second = [1u32.to_le_bytes(), (offset as u32).to_le_bytes(), 1u32.to_le_bytes()].concat();
        second.extend_from_slice(&1u16.to_le_bytes());
        second.extend_from_slice(b"payload\0");
        for value in [1u64, offset as u64] {
            if wide {
                index.extend_from_slice(&value.to_be_bytes());
            } else {
                index.extend_from_slice(&(value as u32).to_be_bytes());
            }
        }
        index.extend_from_slice(b"payload\0");
        let mut archive = b"!<arch>\n".to_vec();
        member(&mut archive, if wide { "/SYM64/" } else { "/" }, &index);
        member(&mut archive, "/", &second);
        member(&mut archive, "data/", b"data");
        let mut malformed = b"!<arch>\n".to_vec();
        member(&mut malformed, "/", &[0xff; 4]);
        member(&mut malformed, "/", &index);
        let storage = LinkStorage::new();
        let context = InputContext::new(&storage, Default::default(), false, false, None);
        let expanded = bald_test_support_par::par(|par| {
            parse_archive_at_path_with_stats(par, &context, "input.a", Path::new("input.a"), &archive, false, 0, true)
        })
        .unwrap();
        assert_eq!(expanded.members().len(), 1);
        bald_test_support_par::par(|par| {
            expanded.with_pairs(par, |_, index| {
                assert_eq!(index.unwrap().names(par, offset), [b"payload".as_slice()]);
            })
        });

        // A later member cannot mask malformed syntax in the first index.
        assert!(
            bald_test_support_par::par(|par| parse_archive_at_path_with_stats(
                par,
                &context,
                "bad.a",
                Path::new("bad.a"),
                &malformed,
                false,
                0,
                true,
            ))
            .is_err()
        );
    }
}

#[test]
fn duplicate_names_retain_physical_offsets() {
    use rayon::prelude::*;
    for threads in [1, 3] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
        for thin in [false, true] {
            for indexed in [false, true] {
                let mut bytes = if thin { b"!<thin>\n".to_vec() } else { b"!<arch>\n".to_vec() };
                let first = 8 + 60 + 16;
                let second = first + 60 + if thin { 0 } else { 2 };
                let mut index =
                    [2u32.to_be_bytes(), (first as u32).to_be_bytes(), (second as u32).to_be_bytes()].concat();
                index.extend_from_slice(b"a\0b\0");
                member(&mut bytes, "/", &index);
                for body in [b"01", b"02"] {
                    if thin {
                        let len = include_bytes!("../Cargo.toml").len();
                        bytes.extend_from_slice(
                            format!("{:<16}{:<12}{:<6}{:<6}{:<8}{len:<10}`\n", "Cargo.toml/", 0, 0, 0, 0).as_bytes(),
                        );
                    } else {
                        member(&mut bytes, "Cargo.toml/", body);
                    }
                }
                let storage = LinkStorage::new();
                let context = InputContext::new(&storage, Default::default(), false, false, None);
                bald_test_support_par::install(&pool, |par| {
                    let parsed = parse_archive_at_path_with_stats(
                        par,
                        &context,
                        "lib.a",
                        Path::new("lib.a"),
                        &bytes,
                        thin,
                        0,
                        indexed,
                    )
                    .unwrap();
                    assert_eq!(parsed.members()[0].name, parsed.members()[1].name);
                    parsed.with_pairs(par, |pairs, index| {
                        assert_eq!(index.is_some(), indexed);
                        let entries: Vec<_> = pairs.collect();
                        for ((member, (at, _)), (offset, name, data)) in
                            entries.into_iter().zip([(first, b"a", b"01"), (second, b"b", b"02")])
                        {
                            assert_eq!(at.get(), offset);
                            if !thin {
                                assert_eq!(member.data, data);
                            }
                            if let Some(index) = index {
                                assert_eq!(index.names(par, at.get()), [name.as_slice()]);
                            }
                        }
                    });
                });
            }
        }
    }
}

#[test]
fn padded_gnu_name_table_keeps_offset_like_text_literal() {
    use rayon::iter::ParallelIterator;

    let mut archive = b"!<arch>\n".to_vec();
    member(&mut archive, "//", b"at 123:long member.o/\n");
    let header = archive.len();
    member(&mut archive, "/0", b"payload");
    let storage = LinkStorage::new();
    let context = InputContext::new(&storage, Default::default(), false, false, None);
    bald_test_support_par::par(|par| {
        let expanded =
            parse_archive_at_path_with_stats(par, &context, "lib.a", Path::new("lib.a"), &archive, false, 0, false)
                .unwrap();
        expanded.with_pairs(par, |pairs, _| {
            let entries: Vec<_> = pairs.collect();
            assert_eq!(entries.len(), 1);
            let (member, (offset, size)) = &entries[0];
            assert_eq!(member.name, "lib.a(at 123:long member.o)");
            assert_eq!(offset.get(), header);
            assert_eq!(*size, 7);
        });
    });
}
