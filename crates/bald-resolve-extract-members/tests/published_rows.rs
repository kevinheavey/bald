use bald_input_storage::LinkStorage;
use bald_input_types::{GsymMeta, LazySym, LoadedFile, MemberSymbols, MemberUnit};
use bald_resolve_lazy_table::build_lazy_table;
use bald_resolve_name_keys::{publish_rows, publish_table, rows, table as latest};
use bald_resolve_types::{name_confirm, name_hash};

#[test]
fn publication_preserves_typed_handles_and_their_key_words() {
    let storage = LinkStorage::new();
    let keys = storage.name_hash().keys();
    let symbols = [LazySym::StrongDef(b"name")];
    let meta = [GsymMeta { h: name_hash(b"name"), c: name_confirm(keys, b"name"), len: 4, flags: 0 }];
    let members = [0, 1].map(|rank| MemberUnit {
        grouped: false.into(),
        has_deplibs: false,
        name: "lib.a(member.o)",
        archive_name_len: 5,
        rank,
        read_until: rank.into(),
        data: &[],
        symbols: MemberSymbols::checked(&symbols, &meta),
    });
    let files = members.each_ref().map(LoadedFile::Lazy);
    let build = || bald_test_support_par::par(|par| build_lazy_table(par, keys, &files, &[(&meta, 1), (&meta, 1)]));
    assert!(latest(&storage).is_none());
    let table = publish_table(&storage, build());
    assert!(std::ptr::eq(latest(&storage).unwrap(), table));
    let entry = table.entry_by_name(keys, b"name").unwrap();
    let bound = table.name_key_bound();
    let input = vec![Some(entry), None, Some(entry)];
    let base = input.as_ptr();
    let published = publish_rows(&storage, bound, input, &[(10, 0, 2), (20, 2, 1), (30, 3, 0)]);
    assert_eq!(published.as_ptr(), base);
    assert_eq!(published[0].unwrap().key(), entry.key());
    assert!(published[1].is_none());
    let (limit, words) = rows(&storage, [(10, 2), (20, 1), (30, 0), (10, 1), (40, 2)].into_iter()).unwrap();
    let word = (entry.key() << 2) | usize::from(entry.multi()) | (usize::from(entry.dup()) << 1);
    assert_eq!(limit, bound);
    assert_eq!(words[0].unwrap(), [word, 0]);
    assert_eq!(words[1].unwrap(), [word]);
    assert_eq!(words[2..], [None, None, None]);
    for _ in 0..2 {
        let newer = publish_table(&storage, build());
        assert!(std::ptr::eq(latest(&storage).unwrap(), newer) && !std::ptr::eq(newer, table));
    }
    assert!(rows(&storage, [(10, 2)].into_iter()).is_none());
    assert_eq!(published[2].unwrap().key(), entry.key());
    assert!(publish_rows(&storage, 0, vec![], &[]).is_empty());
}
