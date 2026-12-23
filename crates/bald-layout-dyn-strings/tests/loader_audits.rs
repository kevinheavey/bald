use bald_args_state::ElfDynamicState;
use bald_binary_read::endian::{ByteOrder, Le};
use bald_dynamic::SharedObject;
use bald_input_storage::LinkStorage;
use bald_input_types::DsoId;
use bald_layout_dyn_strings::strings::{LoaderStrings, append_loader_strings};
use rustc_hash::FxHashSet;

// A shared object with only the mandatory null dynamic symbol. Loader metadata
// is supplied below so the test exercises direct and transitive provenance.
fn empty_dso() -> Vec<u8> {
    let mut bytes = vec![0; 288];
    bytes[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    Le::put_at(&mut bytes, 16, 3u16);
    Le::put_at(&mut bytes, 18, 62u16);
    Le::put_at(&mut bytes, 20, 1u32);
    Le::put_at(&mut bytes, 40, 64u64);
    Le::put_at(&mut bytes, 52, 64u16);
    Le::put_at(&mut bytes, 58, 64u16);
    Le::put_at(&mut bytes, 60, 3u16);
    for (index, kind, offset, size, link, entsize) in [(1, 3u32, 256u64, 1u64, 0u32, 0u64), (2, 11, 264, 24, 1, 24)] {
        let at = 64 + index * 64;
        Le::put_at::<u32>(&mut bytes, at + 4, kind);
        Le::put_at::<u64>(&mut bytes, at + 24, offset);
        Le::put_at::<u64>(&mut bytes, at + 32, size);
        Le::put_at::<u32>(&mut bytes, at + 40, link);
        Le::put_at::<u64>(&mut bytes, at + 56, entsize);
    }
    bytes
}

fn options(depaudit: Option<&str>) -> LoaderStrings<'_> {
    LoaderStrings {
        archive_order: None,
        shared: false,
        soname: None,
        rpath: None,
        audit: None,
        depaudit,
        filter: &[],
        auxiliary: &[],
    }
}

#[test]
fn audits_follow_command_line_provenance_including_dropped_as_needed() {
    let storage = LinkStorage::new();
    let bytes = empty_dso();
    let mut dsos = ["direct.so", "transitive.so", "dropped.so"].map(|name| {
        bald_test_support_par::par(|par| SharedObject::parse(par, &storage, name.into(), name, &bytes, false)).unwrap()
    });
    dsos[0].audit = vec![b"A::dup"];
    dsos[1].indirect = true;
    dsos[1].audit = vec![b"B"];
    dsos[2].as_needed = true;
    dsos[2].audit = vec![b"dup:C"];
    let ids: Vec<_> = (0..3).map(DsoId::from_usize_unchecked).collect();
    let mut strings = vec![0];
    let metadata =
        append_loader_strings(&mut strings, &dsos, &FxHashSet::default(), &ids, options(Some("E:A"))).unwrap();
    assert_eq!(metadata.needed.len(), 1);
    let offset = metadata.depaudit.unwrap().index();
    assert_eq!(&strings[offset..], b"E:A:dup:C\0");
}

#[test]
fn transitive_audits_do_not_create_or_normalize_depaudit() {
    let storage = LinkStorage::new();
    let bytes = empty_dso();
    let mut dso = bald_test_support_par::par(|par| {
        SharedObject::parse(par, &storage, "indirect.so".into(), "indirect.so", &bytes, false)
    })
    .unwrap();
    dso.indirect = true;
    dso.audit = vec![b"transitive"];
    for explicit in [None, Some("A::A")] {
        let mut strings = vec![0];
        let metadata = append_loader_strings(
            &mut strings,
            std::slice::from_ref(&dso),
            &FxHashSet::default(),
            &[DsoId::from_usize_unchecked(0)],
            options(explicit),
        )
        .unwrap();
        assert!(metadata.needed.is_empty());
        assert_eq!(
            metadata.depaudit.map(|offset| &strings[offset.index()..strings.len() - 1]),
            explicit.map(str::as_bytes)
        );
    }
}

/// GNU ld keeps the last filter and ld.lld all of them. Their offsets lead to
/// the names, for equal, distinct and empty ones.
#[test]
fn filter_options_reach_the_loader_string_offsets() {
    for lld in [false, true] {
        for latest in ["", "a", "b", "libother.so.1"] {
            let soname = lld.then_some("so");
            let mut state = ElfDynamicState::default();
            state.push_filter("a", lld);
            state.push_filter(latest, lld);
            let auxiliary = [latest.to_owned(), "a".to_owned()];
            let options = LoaderStrings {
                shared: true,
                soname,
                filter: &state.args.filter,
                auxiliary: &auxiliary,
                ..options(None)
            };
            let mut table = vec![0, b'X', 0];
            let names = append_loader_strings(&mut table, &[], &FxHashSet::default(), &[], options).unwrap();
            let name =
                |at: u32| table[at as usize..].split(|&b| b == 0).next().map(|name| str::from_utf8(name).unwrap());
            assert_eq!(names.soname.and_then(|at| name(at.get())), soname);
            let filters: Vec<_> = names.filters.iter().filter_map(|at| name(at.get())).collect();
            assert_eq!(filters, ["a", latest][usize::from(!lld)..]);
            assert!(names.auxiliaries.iter().filter_map(|at| name(at.get())).eq([latest, "a"]));
        }
    }
}
