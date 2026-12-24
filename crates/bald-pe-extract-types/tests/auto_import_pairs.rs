use bald_pe_archive_names::ArchiveNames;
use bald_pe_extract_types::auto_import;

/// Known pairs give the same aliases as name lookups, including a bare
/// spelling only another member defines and one nothing defines.
#[test]
fn paired_aliases_match_looked_up_aliases() {
    let index: Vec<(&[u8], u64)> = vec![
        (b"CreateFileW", 10),
        (b"__imp_CreateFileW", 10),
        (b"__imp_errno", 20),
        (b"__imp_lonely", 30),
        (b"errno", 40),
        (b"__imp_ReadFile", 50),
        (b"ReadFile", 50),
    ];
    let build = || {
        let mut names = ArchiveNames::default();
        let ids: Vec<usize> = index.iter().map(|&(name, _)| names.intern(name)).collect();
        (names, ids)
    };
    let (mut looked, _) = build();
    let (mut paired, ids) = build();
    let expected = bald_test_support_par::par(|par| auto_import::aliases(par, &mut looked));
    let mut bare_of = vec![usize::MAX; paired.symbol_count()];
    (bare_of[ids[1]], bare_of[ids[5]]) = (ids[0], ids[6]);
    let got = bald_test_support_par::par(|par| auto_import::aliases_paired(par, &mut paired, &bare_of));
    assert_eq!(got, expected);
    assert_eq!(paired.symbol_count(), looked.symbol_count());
    assert_eq!(paired.lookup(b"lonely"), looked.lookup(b"lonely"));
}
