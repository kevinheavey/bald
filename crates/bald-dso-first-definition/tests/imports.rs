use bald_dso_definitions::{Map, name_hash};
use bald_dso_first_definition::FirstDefinitions;
use bald_dynamic::SharedObject;
use bald_input_storage::LinkStorage;

// Give shared_image's f3 and f1 one GNU hash bucket.
fn library() -> Vec<u8> {
    let mut image = bald_test_support_elf_images::shared_image(0x12);
    image.resize(image.len().next_multiple_of(8), 0);
    let at = image.len();
    let words = [1, 1, 1, 5, u32::MAX, u32::MAX, 1, name_hash(b"f3") & !1, name_hash(b"f1") | 1];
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
    let bytes = library();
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
