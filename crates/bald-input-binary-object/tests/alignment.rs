use bald_binary_read::endian::{ByteOrder, Le};
use bald_input_binary_object::binary_object;
use bald_input_storage::LinkStorage;

/// The `.data` of a `-b binary` input is byte-aligned in every personality,
/// as in GNU ld, so the blob directly follows the preceding data (gold PR
/// 6584; Bald gave it eight-byte alignment under LLD semantics before).
#[test]
fn binary_data_is_byte_aligned_even_when_empty() {
    let storage = LinkStorage::new();
    for payload in [b"abc".as_slice(), b"".as_slice()] {
        let object = binary_object(&storage, std::path::Path::new("blob"), payload);
        let shoff = Le::get_at::<u64>(object, 40) as usize;
        let data = shoff + 64;
        let alignment = Le::get_at::<u64>(object, data + 48);
        assert_eq!(alignment, 1);
    }
}
