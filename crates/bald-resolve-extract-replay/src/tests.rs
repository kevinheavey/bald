use super::*;
use bald_input_name::NameHashContext;
use bald_input_types::{FileId, GsymMeta, LazySym, LoadedFile, MemberSymbols, MemberUnit};
use bald_resolve_extract_members::{MemberResolver, resolve_lazy_members};
use bald_resolve_extract_shadows::DsoShadows;
use bald_resolve_extract_types::WhyReferrer;
use bald_resolve_lazy_table::{Definition, build_lazy_table};
use bald_resolve_types::{name_confirm, name_hash};

/// Enough symbols for members to be resolved up front.
const NAMES: usize = 1 << 17;

/// A walk is taken as repeated only if it starts from the same rows and
/// references, and if the last one ended after one round.
#[test]
fn only_an_identical_start_resumes_the_last_end() {
    let context = NameHashContext::default();
    let keys = context.keys();
    let names: Vec<String> = (0..NAMES).map(|name| format!("n{name}")).collect();
    let defines: Vec<_> = names.iter().map(|name| LazySym::StrongDef(name.as_bytes())).collect();
    let uses = [LazySym::StrongUndef(b"n7")];
    let meta = |syms: &[LazySym<'_>]| -> Vec<GsymMeta> {
        let row = |name: &[u8]| GsymMeta {
            len: name.len() as u32,
            flags: 0,
            h: name_hash(name),
            c: name_confirm(keys, name),
        };
        syms.iter().map(|symbol| row(symbol.name())).collect()
    };
    let (a, b) = (meta(&uses), meta(&defines));
    let member = |name, rank, symbols| MemberUnit {
        grouped: false.into(),
        has_deplibs: false,
        name,
        archive_name_len: 3,
        rank,
        read_until: Default::default(),
        data: &[],
        symbols,
    };
    let files = [
        LoadedFile::Lazy(&member("a.a(uses)", 2, MemberSymbols::checked(&uses, &a))),
        LoadedFile::Lazy(&member("b.a(defines)", 4, MemberSymbols::checked(&defines, &b))),
    ];
    let lazy_metadata = [(&a[..], 0), (&b[..], NAMES)];
    bald_test_support_par::par(|par| {
        let table = build_lazy_table(par, keys, &files, &lazy_metadata);
        let entry = |name: &[u8]| table.entry_by_name(keys, name).unwrap();
        let shadows = DsoShadows::default();
        let resolved = |shadows| {
            let resolver = MemberResolver {
                name_hash_keys: keys,
                lazy_metadata: &lazy_metadata,
                lazy: &table,
                rename: &|_| None,
                has_wrap: false,
                shadows,
            };
            resolve_lazy_members(par, &files, resolver)
        };
        // An object after the archives' first provider hides the reference.
        let mut hiding = DsoShadows::default();
        hiding.regular_definition(entry(b"n7").key(), 0);
        assert!(resolved(&shadows).member(0)[0].is_some() && resolved(&hiding).member(0)[0].is_none());

        let start = |name: &[u8]| Worklist {
            lazy: &table,
            read_definitions: Vec::new(),
            queue: vec![QueueEntry::new::<false>(&table, entry(name))],
            causes: vec![(b"cause".as_slice(), WhyReferrer::File(FileId::from_usize_unchecked(0)))],
            live: vec![false; 2],
            order: Vec::new(),
            drawing: Vec::new(),
        };
        let chosen = || Chosen::in_scan_order(&table, files.len());
        struct Next<'a> {
            name: &'a [u8],
            hide: bool,
            passes: Vec<Option<u32>>,
            rounds: usize,
            repeatable: bool,
        }
        let same = || Next { name: b"n1", hide: false, passes: Vec::new(), rounds: 1, repeatable: true };
        let resumes = |next: Next<'_>| {
            table.reset_states(par);
            let mut memo = Memo::default();
            assert!(!memo.resume(par, &mut start(b"n1"), &mut chosen(), true), "there was no walk");
            entry(b"n1").raise_definition(&table, Definition::Weak);
            memo.ended(next.rounds);
            memo.walked_rows(resolved(&shadows));
            let mut walked = chosen();
            walked.missed_late = true;
            memo.keep(par, &table, walked, (&[false, true], &[1], &[(1, 1)]));
            table.reset_states(par);
            memo.compare_rows(par, &resolved(if next.hide { &hiding } else { &shadows }));
            let (mut worklist, mut now) = (start(next.name), chosen());
            now.library_passes = next.passes;
            let resumed = memo.resume(par, &mut worklist, &mut now, next.repeatable);
            let state = entry(b"n1").definition_state(&table);
            if resumed {
                assert_eq!((worklist.live, worklist.order), (vec![false, true], vec![1]));
                assert!(worklist.queue.is_empty() && worklist.causes.is_empty() && !now.missed_late);
                assert_eq!(now.load_at, [(1, 1)]);
                assert!(state == Definition::Weak);
            } else {
                assert_eq!((worklist.live, worklist.queue.len()), (vec![false; 2], 1));
                assert!(state == Definition::None);
            }
            resumed
        };
        assert!(resumes(same()));
        assert!(!resumes(Next { name: b"n2", ..same() }));
        assert!(!resumes(Next { hide: true, ..same() }));
        assert!(!resumes(Next { passes: vec![None, Some(0)], ..same() }));
        assert!(!resumes(Next { rounds: 2, ..same() }));
        assert!(!resumes(Next { repeatable: false, ..same() }));
    });
}
