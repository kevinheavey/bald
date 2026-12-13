use bald_binary_read::endian::{ByteOrder, Le};
use bald_input_parse::parse_object;
use bald_input_storage::LinkStorage;
use bald_input_types::{GsymMeta, LazyRows, LazySym, LoadedFile, MemberUnit};
use bald_resolve_extract_seeds::collect_eager_seeds;
use bald_resolve_extract_shadows::common_names::Names;
use bald_resolve_extract_types::{ExtractionInput, ExtractionView};
use bald_resolve_lazy_table::build_lazy_table;
use bald_resolve_types::{name_confirm, name_hash};

fn reference_image() -> Vec<u8> {
    let mut bytes = vec![0; 312];
    bytes[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    for (at, value) in [(16, 1u16), (18, 62), (52, 64), (58, 64), (60, 3)] {
        Le::put_at::<u16>(&mut bytes, at, value);
    }
    Le::put_at(&mut bytes, 20, 1u32);
    Le::put_at(&mut bytes, 40, 64u64);
    bytes[256..262].copy_from_slice(b"\0hook\0");
    for (section, kind, offset, size, link, info, entry) in
        [(1, 3u32, 256u64, 6u64, 0u32, 0u32, 0u64), (2, 2, 264, 48, 1, 1, 24)]
    {
        let at = 64 + section * 64;
        Le::put_at::<u32>(&mut bytes, at + 4, kind);
        Le::put_at::<u64>(&mut bytes, at + 24, offset);
        Le::put_at::<u64>(&mut bytes, at + 32, size);
        Le::put_at::<u32>(&mut bytes, at + 40, link);
        Le::put_at::<u32>(&mut bytes, at + 44, info);
        Le::put_at(&mut bytes, at + 48, 1u64);
        Le::put_at::<u64>(&mut bytes, at + 56, entry);
    }
    Le::put_at(&mut bytes, 288, 1u32);
    bytes[292] = 0x10;
    bytes
}

struct Summary<'a> {
    symbols: &'a [LazySym<'a>],
    metadata: &'a [GsymMeta],
    rank: u32,
    read_until: u32,
    plugin: bool,
    lazy: bool,
}
impl<'a> ExtractionInput<'a> for Summary<'a> {
    fn rank(&self) -> u32 {
        self.rank
    }
    fn read_until(&self) -> u32 {
        self.read_until
    }
    fn is_plugin_input(&self) -> bool {
        self.plugin
    }
    fn extraction_view(&self) -> ExtractionView<'_, 'a> {
        ExtractionView::Summary {
            name: "lib.a(input)",
            data: &[],
            syms: LazyRows::Ready(self.symbols),
            meta: self.metadata,
            lazy: self.lazy,
        }
    }
}

#[test]
fn eager_mixed_native_references_keep_the_original_archive_frontier() {
    for (plugin, mixed, forward, grouped, rescan, wrapped) in [
        (false, false, false, false, false, false),
        (true, false, false, false, false, false),
        (true, true, false, false, false, false),
        (true, true, true, false, false, false),
        (true, true, false, true, false, false),
        (true, true, false, false, true, false),
        (true, true, false, false, false, true),
    ] {
        let storage = LinkStorage::new();
        let keys = storage.name_hash().keys();
        let reference_name = if wrapped { b"original".as_slice() } else { b"hook" };
        let row = |name: &[u8], flags| GsymMeta {
            len: name.len() as u32,
            flags,
            h: name_hash(name),
            c: name_confirm(keys, name),
        };
        let references = [LazySym::StrongUndef(reference_name)];
        let metadata = [row(reference_name, if mixed { GsymMeta::NATIVE_PLUGIN_SUMMARY } else { 0 })];
        let definitions = [LazySym::StrongDef(b"hook")];
        let defined = [row(b"hook", 0)];
        let mut files = [
            Summary {
                symbols: &definitions,
                metadata: &defined,
                rank: if forward { 6 } else { 2 },
                read_until: if rescan { u32::MAX } else { 0 },
                plugin: false,
                lazy: true,
            },
            Summary {
                symbols: &references,
                metadata: &metadata,
                rank: if grouped { 2 } else { 4 },
                read_until: 0,
                plugin,
                lazy: false,
            },
        ];
        let mut lazy_metadata = [(&defined[..], 1), (&[][..], 0)];
        if forward {
            files.swap(0, 1);
            lazy_metadata.swap(0, 1);
        }
        let table = bald_test_support_par::par(|par| build_lazy_table(par, keys, &files, &lazy_metadata));
        let rename = |name: &[u8]| (wrapped && name == b"original").then_some(b"hook".as_slice());
        let seeds = bald_test_support_par::par(|par| {
            collect_eager_seeds(par, keys, &files, &table, &rename, wrapped, false, (None, &Names::default()))
        });
        let queue = seeds[usize::from(!forward)].queue();
        assert_eq!(queue.len(), 1);
        assert_eq!(queue[0].blocked, plugin && !forward && !grouped && !rescan);
    }
}

#[test]
fn materialized_native_payload_does_not_reopen_a_passed_archive() {
    for (marked, lld, forward, group, rescan) in [
        (false, false, false, false, false),
        (true, false, false, false, false),
        (true, false, false, false, true),
        (true, false, true, false, false),
        (true, false, false, true, false),
        (true, true, false, false, false),
    ] {
        let storage = LinkStorage::new();
        let keys = storage.name_hash().keys();
        let bytes = reference_image();
        let reference = bald_test_support_par::par(|par| parse_object(par, &storage, "payload.o", &bytes)).unwrap();
        reference.origin = reference.origin.with_rank(if group { 2 } else { 4 });
        if marked {
            let mut metadata = reference.gsym_meta.to_vec();
            metadata[0].flags |= GsymMeta::NATIVE_PLUGIN_OBJECT;
            reference.gsym_meta = storage.retain(metadata).as_slice();
        }
        let defined = [GsymMeta { len: 4, flags: 0, h: name_hash(b"hook"), c: name_confirm(keys, b"hook") }];
        let symbols = [LazySym::StrongDef(b"hook")];
        let provider = MemberUnit {
            name: "lib.a(hook.o)",
            data: &[],
            archive_name_len: 5,
            rank: if forward { 6 } else { 2 },
            read_until: if rescan { u32::MAX } else { 0 }.into(),
            grouped: group.into(),
            has_deplibs: false,
            symbols: bald_input_types::MemberSymbols::checked(&symbols, &defined),
        };
        let mut files = [LoadedFile::Lazy(&provider), LoadedFile::Eager(reference)];
        let mut metadata = [(&defined[..], 1), (&[][..], 0)];
        if forward {
            files.swap(0, 1);
            metadata.swap(0, 1);
        }
        let mut table = bald_test_support_par::par(|par| build_lazy_table(par, keys, &files, &metadata));
        if lld {
            table.choose_as_lld();
        }
        let seeds = bald_test_support_par::par(|par| {
            collect_eager_seeds(par, keys, &files, &table, &|_| None, false, false, (None, &Names::default()))
        });
        let queue = seeds[usize::from(!forward)].queue();
        assert_eq!(queue.len(), 1);
        assert_eq!(queue[0].blocked, marked && !lld && !forward && !group);
        assert!(!queue[0].local, "native default visibility is preserved");
    }
}

#[test]
fn split_object_keeps_reference_names_across_the_symbol_range_boundary() {
    let storage = LinkStorage::new();
    let keys = storage.name_hash().keys();
    let names: [&[u8]; 2] = [b"hook", b"last"];
    let definitions = names.map(LazySym::StrongDef);
    let metadata = names.map(|name| GsymMeta { len: 4, flags: 0, h: name_hash(name), c: name_confirm(keys, name) });
    let provider = MemberUnit {
        name: "lib.a(both.o)",
        data: &[],
        archive_name_len: 5,
        rank: 2,
        read_until: Default::default(),
        grouped: false.into(),
        has_deplibs: false,
        symbols: bald_input_types::MemberSymbols::checked(&definitions, &metadata),
    };

    // The final symbol falls in a separate scan. Only its string offset differs.
    let chunk = 1 << 15;
    let mut image = reference_image();
    image[262..267].copy_from_slice(b"last\0");
    Le::put_at(&mut image, 64 + 64 + 32, 11u64);
    Le::put_at(&mut image, 64 + 128 + 24, 272u64);
    Le::put_at(&mut image, 64 + 128 + 32, 24 * (chunk as u64 + 2));
    let symbol = image.split_off(288);
    image.resize(296, 0);
    for _ in 0..=chunk {
        image.extend_from_slice(&symbol);
    }
    Le::put_at(&mut image, 296 + chunk * 24, 6u32);
    let reference = bald_test_support_par::par(|par| parse_object(par, &storage, "refs.o", &image)).unwrap();
    let files = [LoadedFile::Eager(reference), LoadedFile::Lazy(&provider)];
    let table = bald_test_support_par::par(|par| build_lazy_table(par, keys, &files, &[(&[], 0), (&metadata, 2)]));
    for trace in [false, true] {
        let seeds = bald_test_support_par::par(|par| {
            collect_eager_seeds(par, keys, &files, &table, &|_| None, false, trace, (None, &Names::default()))
        });
        let seed = &seeds[0];
        assert_eq!(seed.queue().len(), chunk + 1);
        for (entry, name) in seed.queue()[chunk - 1..].iter().zip(names) {
            assert_eq!(entry.entry.key(), table.entry_by_name(keys, name).unwrap().key());
        }
        if trace {
            assert_eq!(&seed.names()[chunk - 1..], &names);
        } else {
            assert!(seed.names().is_empty());
        }
    }
}
