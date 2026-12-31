use bald_dso_definitions::{Map, name_hash};
use bald_dso_first_definition::FirstDefinitions;
use bald_dynamic::SharedObject;
use bald_input_storage::LinkStorage;

// Give shared_image's f3 and a second symbol one GNU hash bucket.
fn library(second: &[u8; 2]) -> Vec<u8> {
    let mut image = bald_test_support_elf_images::shared_image(0x12);
    image[324..326].copy_from_slice(second);
    image.resize(image.len().next_multiple_of(8), 0);
    let at = image.len();
    let words = [1, 1, 1, 5, u32::MAX, u32::MAX, 1, name_hash(b"f3") & !1, name_hash(second) | 1];
    for word in words {
        image.extend(word.to_le_bytes());
    }
    image.resize(image.len().next_multiple_of(8), 0);
    let headers = image.len();
    image.extend_from_within(64..320);
    image[40..48].copy_from_slice(&(headers as u64).to_le_bytes());
    image[60..62].copy_from_slice(&5u16.to_le_bytes());
    let mut hash = [0; 64];
    hash[4..8].copy_from_slice(&bald_elf_types::SHT_GNU_HASH.to_le_bytes());
    hash[24..32].copy_from_slice(&(at as u64).to_le_bytes());
    hash[32..40].copy_from_slice(&36u64.to_le_bytes());
    hash[40..44].copy_from_slice(&2u32.to_le_bytes());
    image.extend(hash);
    image
}

#[test]
fn the_index_can_wait_only_if_every_strong_import_is_accounted_for() {
    let storage = LinkStorage::new();
    let bytes = library(b"f1");
    bald_test_support_par::par(|par| {
        let mut provider = SharedObject::parse(par, &storage, "l.so".into(), "l.so", &bytes, false).unwrap();
        let mut user = provider.with_defs(Map::default());
        user.needed = vec![b"l.so"];
        // Right at the index threshold. Repeated inputs are distinct search slots.
        user.strong_undefs = vec![(b"f1", None); 1024];
        let prepare = |user: &SharedObject, lld| {
            FirstDefinitions::for_imports(par, vec![&provider; 2048], &[user], lld)
                .map(|(index, _)| (index.is_indexed(), index.has_key(b"missing")))
        };
        assert!(prepare(&user, false).is_none());
        // A single indirect import fits the full search budget. More
        // misses fall back to the index even if it can answer them all.
        user.strong_undefs.pop();
        assert_eq!(prepare(&user, false), Some((false, false)));
        let mut indirect = provider.with_defs(Map::default());
        indirect.needed.clear();
        indirect.strong_undefs = vec![(b"f1", None)];
        let all = [&user, &indirect];
        assert!(FirstDefinitions::for_imports(par, vec![&provider; 2048], &all, false).is_none());
        user.strong_undefs.push((b"f1", None));
        user.needed.clear();
        assert_eq!(prepare(&user, false), Some((true, false)));
        user.needed.push(b"l.so");
        user.strong_undefs[0] = (b"missing", None);
        assert_eq!(prepare(&user, false), Some((true, false)));
        let mut request = user.strong_undefs[0].1.unwrap_or_default();
        request.name = b"V1";
        request.file = b"absent.so";
        user.strong_undefs[0].1 = Some(request);
        assert!(prepare(&user, true).is_none());
        assert!(prepare(&user, false).is_some());
        user.strong_undefs.clear();
        assert!(prepare(&user, false).is_none());
        user.strong_undefs = vec![(b"f1", None); 1024];
        provider.defs.map_mut().remove(b"f1".as_slice());
        let after_edit = FirstDefinitions::for_imports(par, vec![&provider; 4096], &[&user], false)
            .map(|(index, _)| (index.is_indexed(), index.has_key(b"f1")));
        assert_eq!(after_edit, Some((true, false)));
    });
}

#[test]
fn a_sample_can_start_a_search_but_cannot_answer_it() {
    let storage = LinkStorage::new();
    let bytes = library(b"f1");
    let more = library(b"f4");
    bald_test_support_par::par(|par| {
        let first = SharedObject::parse(par, &storage, "l.so".into(), "l.so", &bytes, false).unwrap();
        let other = SharedObject::parse(par, &storage, "other.so".into(), "other.so", &more, false).unwrap();
        let mut user = first.with_defs(Map::default());
        user.needed = vec![b"l.so"; 16];
        user.needed.push(b"other.so");
        // Put the second library beyond the short search. Exercise repeated
        // promotions and leave a final partial chunk.
        let mut dsos = vec![&first; 2047];
        dsos.push(&other);
        let keys = dsos.iter().map(|d| d.key_count()).sum::<usize>();
        let count = keys / 3;
        assert!(count > 1024);
        user.strong_undefs = vec![(b"f1", None); count];
        for i in (3..count).step_by(8) {
            user.strong_undefs[i].0 = b"f4";
        }
        let prepare = |user: &SharedObject, lld| {
            FirstDefinitions::for_imports(par, dsos.clone(), &[user], lld).map(|(index, _)| {
                assert!(index.is_indexed());
                assert_eq!(index.get(b"f1").unwrap().0, 0);
                assert_eq!(index.get(b"f4").unwrap().0, 2047);
                index.has_key(b"missing")
            })
        };
        assert!(prepare(&user, false).is_none());
        user.strong_undefs.push((b"f1", None));
        assert_eq!(prepare(&user, false), Some(false));
        user.strong_undefs.pop();
        // The last name can come from an indirect provider. A lookup
        // there is enough if it succeeds within the full-search budget.
        // Leave the common case of nearby names to the direct search.
        user.needed.pop();
        user.strong_undefs.fill((b"f1", None));
        user.strong_undefs[count - 1] = (b"f4", None);
        assert!(prepare(&user, false).is_none());
        // If a sampled name needs a full search, decline this shortcut
        // before scanning all imports. The first providers stay the same.
        user.strong_undefs.swap(0, count - 1);
        assert_eq!(prepare(&user, false), Some(false));
        user.strong_undefs[0] = (b"f1", None);
        // Even a good sample must not permit unbounded full searches.
        user.strong_undefs[count - 16..].fill((b"f4", None));
        assert_eq!(prepare(&user, false), Some(false));
        user.strong_undefs.fill((b"f1", None));
        user.strong_undefs[count - 1] = (b"missing", None);
        assert_eq!(prepare(&user, false), Some(false));
        // A base name alone cannot satisfy a version request. LLD ignores
        // a request naming an absent library.
        user.strong_undefs[count - 1].0 = b"f1";
        let need = user.strong_undefs[count - 1].1.get_or_insert_default();
        need.name = b"V1";
        need.file = b"absent.so";
        assert_eq!(prepare(&user, false), Some(false));
        assert!(prepare(&user, true).is_none());
    });
}

#[test]
fn the_index_still_decides_when_a_direct_lookup_disagrees() {
    let storage = LinkStorage::new();
    let bytes = library(b"f1");
    let mut stale = library(b"f4");
    // Rename the export without updating its GNU hash.
    stale[324..326].copy_from_slice(b"f7");
    bald_test_support_par::par(|par| {
        let first = SharedObject::parse(par, &storage, "l.so".into(), "l.so", &bytes, false).unwrap();
        let other = SharedObject::parse(par, &storage, "l.so".into(), "l.so", &stale, false).unwrap();
        let mut user = first.with_defs(Map::default());
        user.needed = vec![b"l.so"];
        let mut dsos = vec![&first; 2047];
        dsos.push(&other);
        let count = dsos.iter().map(|d| d.key_count()).sum::<usize>() / 3;
        user.strong_undefs = vec![(b"f3", None); count];
        assert!(FirstDefinitions::for_imports(par, dsos.clone(), &[&user], false).is_none());
        user.strong_undefs[count - 1] = (b"f7", None);
        let (index, _) = FirstDefinitions::for_imports(par, dsos, &[&user], false).unwrap();
        assert!(index.is_indexed());
        assert!(index.has_key(b"f7"));
        assert!(!index.has_key(b"f4"));
        // The two providers have the same SONAME and both export f3.
        assert_eq!(index.get(b"f3").unwrap().0, 0);
    });
}
