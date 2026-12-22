use bald_input_name::NameHashContext;
use bald_input_types::{GsymMeta, LazySym, LoadedFile, MemberSymbols, MemberUnit};
use bald_resolve_lazy_table::build_lazy_table;
use bald_resolve_names::KeyProbe;

#[test]
fn production_counts_definitions_but_only_numbers_distinct_names() {
    let context = NameHashContext::default();
    // All three names share a Bloom bit. The two names in shard zero
    // also share a confirmation, so only their lengths distinguish them.
    let h = u64::MAX - 15;
    for workers in [1, 4] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        for count in [0, 16_383, 16_384, 16_385] {
            let mut syms = vec![LazySym::StrongDef(b"x"); count];
            let mut meta = vec![GsymMeta { h: h + 15, c: 8, len: 1, flags: 0 }; count];
            if count != 0 {
                // 65 definitions in shard zero need two words. The last of
                // them gets the next ordinal, regardless of the duplicates.
                syms[1..65].fill(LazySym::StrongDef(b"yy"));
                meta[1..65].fill(GsymMeta { h, c: 7, len: 2, flags: 0 });
                syms[65] = LazySym::StrongDef(b"y");
                meta[65] = GsymMeta { h, c: 7, len: 1, flags: 0 };
            }
            let member = MemberUnit {
                has_deplibs: false,
                grouped: Default::default(),
                name: "a.a(x.o)",
                archive_name_len: 3,
                rank: 0,
                read_until: Default::default(),
                data: &[],
                symbols: MemberSymbols::checked(&syms, &meta),
            };
            let files = [LoadedFile::Lazy(&member)];
            let table = bald_test_support_par::install(&pool, |par| {
                build_lazy_table(par, context.keys(), &files, &[(&meta, count)])
            });
            let keys = [table.key(h + 15, 8, 1), table.key(h, 7, 2), table.key(h, 7, 1)];
            assert_eq!(table.key(h, 7, 3), None);
            if count < 16_384 {
                assert_eq!(table.key_ranges(), None);
                assert_eq!(table.name_key_bound(), count + 1);
                assert_eq!(keys, if count == 0 { [None; 3] } else { [Some(1), Some(2), Some(3)] });
            } else {
                let mut ranges = [128; 17];
                ranges[0] = 0;
                ranges[16] = 128 + (count - 65).next_multiple_of(64);
                assert_eq!(table.key_ranges(), Some(&ranges[..]));
                assert_eq!(table.name_key_bound(), ranges[16] + 1);
                assert_eq!(keys, [Some(129), Some(1), Some(2)]);
            }
        }
    }
}
