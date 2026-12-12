use bald_pe_driver_entry::main_definitions;
use bald_pe_extract_types::{CachedArchive, ExtractionCache};

fn archive(names: &[&'static [u8]]) -> CachedArchive<'static> {
    CachedArchive {
        members: Default::default(),
        lazy_object: false,
        index: std::sync::Arc::new(names.iter().map(|&name| (name, 0)).collect()),
        index_ids: Default::default(),
        sorted_index: Default::default(),
    }
}

fn indexed(names: &[&'static [u8]], i386: bool) -> [bool; 4] {
    let mut cache = ExtractionCache::default();
    cache.archives.insert(0, archive(names));
    bald_test_support_par::par(|par| main_definitions(par, &mut None, &mut cache, i386))
}

#[test]
fn plain_mangled_and_stdcall_mains_keep_all_four_inference_bits() {
    assert_eq!(indexed(&[b"main", b"wmain", b"WinMain", b"wWinMain"], false), [true; 4]);
    assert_eq!(
        indexed(&[b"?main@@YAHXZ", b"?wmain@@YAHXZ", b"?WinMain@@YAHXZ", b"?wWinMain@@YAHXZ"], false),
        [true; 4]
    );
    assert_eq!(indexed(&[b"_main", b"_wmain", b"_WinMain@16", b"_wWinMain@16"], true), [true; 4]);
    assert_eq!(indexed(&[b"@main@12", b"_wmain@12", b"WinMain@@16", b"wWinMain@@16"], true), [true; 4]);
}

#[test]
fn prefix_lookalikes_and_undefined_names_do_not_infer_a_main() {
    assert_eq!(
        indexed(&[b"main_helper", b"wmain_other", b"WinMainHelper", b"wWinMainMore", b"_main"], false),
        [false; 4]
    );
    let mut cache = ExtractionCache::default();
    cache.names.intern(b"main");
    assert_eq!(bald_test_support_par::par(|par| main_definitions(par, &mut None, &mut cache, false)), [false; 4]);
}

/// lld-link infers the entry before it reads a library only a member the
/// entry pulls names: that library's `WinMain` does not count.
#[test]
fn only_libraries_read_before_the_entry_infer_it() {
    let mut cache = ExtractionCache::default();
    cache.archives.insert(1, archive(&[b"wWinMain"]));
    cache.archives.insert(2, archive(&[b"WinMain"]));
    cache.stage_one = Some((0, vec![1]));
    assert_eq!(
        bald_test_support_par::par(|par| main_definitions(par, &mut None, &mut cache, false)),
        [false, false, false, true]
    );
    cache.stage_one = Some((0, vec![1, 2]));
    assert_eq!(
        bald_test_support_par::par(|par| main_definitions(par, &mut None, &mut cache, false)),
        [false, false, true, true]
    );
    cache.stage_one = None;
    assert_eq!(
        bald_test_support_par::par(|par| main_definitions(par, &mut None, &mut cache, false)),
        [false, false, true, true]
    );
}
