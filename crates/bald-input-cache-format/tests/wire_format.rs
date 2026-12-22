use bald_binary_read::endian::{ByteOrder, Le};
use bald_cache_output_identity::{CacheOutputIdentity, OUTPUT_DIGEST_LEN, OutputDigest};
use bald_input_cache_format::{CacheHeader, recorded::StrictChurn};
use bald_input_name::{MetadataIdentity, NameHashContext};
use std::num::NonZeroU64;

#[test]
fn header_codec_preserves_the_existing_wire_layout() {
    let context = NameHashContext::default();
    let keys = context.keys();
    let data_offset = CacheHeader::data_offset(1).unwrap();
    let mut data = vec![0u8; data_offset + 64];
    let header = CacheHeader {
        generation: bald_input_cache_format::Generation([0x19; 16]),
        elf_state: None,
        code_root: bald_input_cache_format::CodeRoot::state_map([0x39; 16]),
        entry_count: 1,
        args_hash: 0x11,
        rename_args_hash: 0x22,
        strict_churn: StrictChurn::from_hashes(0x11, 0x11),
        output: CacheOutputIdentity::new(
            MetadataIdentity { size: 0x33, mtime_ns: 0x44, inode: 0x55, device: 0x66 },
            0x77,
        )
        .with_digest(Some(OutputDigest::new(Some(0x88), [0x99; OUTPUT_DIGEST_LEN]))),
        notes_offset: data_offset,
        notes_len: 64,
        build_id_offset: 0x77,
        build_id_len: 20,
        build_id_kind: 1,
        incremental: true,
        recent_relink: false,
        size_relocations: true,
    };
    header.encode_into(keys, &mut data);
    assert_eq!(CacheHeader::decode(&data), Some(header));
    let prefix = &data[..CacheHeader::DATA_START];
    assert_eq!(CacheHeader::decode_prefix(prefix, data.len()), Some(header));
    assert!(CacheHeader::decode_prefix(prefix, data.len() + 1).is_none());
    assert!(CacheHeader::decode_prefix(&prefix[1..], data.len()).is_none());
    assert_eq!(&data[44..60], &[0x19; 16]);
    assert_eq!(&data[200..216], &[0x39; 16]);
    let mut updated = data.clone();
    let mut expected = header;
    expected.code_root = bald_input_cache_format::CodeRoot::state_map([0xa9; 16]);
    for patch in [
        CacheHeader::code_root_patch(expected.code_root),
        CacheHeader::generation_patch(bald_input_cache_format::Generation([0xd1; 16])),
    ] {
        updated[patch.offset()..patch.offset() + 16].copy_from_slice(patch.bytes());
        if patch.offset() == 44 {
            expected.generation = bald_input_cache_format::Generation([0xd1; 16]);
        }
        let mut full = vec![0; data.len()];
        expected.encode_into(keys, &mut full);
        assert_eq!(updated, full);
        assert_eq!(CacheHeader::decode(&updated), Some(expected));
    }
    assert_eq!(CacheHeader::decode_name_hash_keys(&data).unwrap(), *keys.words());
    assert_eq!(Le::read::<u64>(&data, 32), Some(header.args_hash));
    assert_eq!(Le::read::<u64>(&data, 120), Some(0x33));
    assert_eq!(Le::read::<u64>(&data, 136), Some(0x77));

    assert_eq!(header.strict_churn.for_command(NonZeroU64::new(0x11)), NonZeroU64::new(0x11));
    assert_eq!(header.strict_churn.for_command(NonZeroU64::new(0x22)), None);
    data[64] ^= 1;
    assert!(CacheHeader::decode(&data).is_none());
    data[64] ^= 1;
    for (strict, churn) in [(0x11, 0x22), (0, 0), (0x11, 0)] {
        let legacy = CacheHeader { strict_churn: StrictChurn::from_hashes(strict, churn), ..header };
        legacy.encode_into(keys, &mut data);
        assert_eq!(Le::read::<u64>(&data, 64), Some(0));
        assert_eq!(CacheHeader::decode(&data).unwrap().strict_churn.for_command(NonZeroU64::new(strict)), None);
    }
    let marker = CacheHeader::elf_state_patch(std::num::NonZeroU128::MIN);
    let field = marker.offset()..marker.offset() + marker.bytes().len();
    data[field.clone()].copy_from_slice(marker.bytes());
    assert_eq!(CacheHeader::decode(&data).unwrap().elf_state, Some(std::num::NonZeroU128::MIN));
    for offset in field {
        data[offset] ^= 1;
        assert!(CacheHeader::decode(&data).is_none());
        data[offset] ^= 1;
    }
    let patch = CacheHeader::output_times_patch(909, 919);
    data[patch.offset()..patch.offset() + patch.bytes().len()].copy_from_slice(patch.bytes());
    let output = CacheHeader::decode(&data).unwrap().output;
    let expected = CacheOutputIdentity::new(MetadataIdentity { mtime_ns: 909, ..header.output.identity() }, 919)
        .with_digest(header.output.digest());
    assert_eq!(output, expected);
}

#[cfg(kani)]
#[kani::proof]
fn cached_churn_identity_belongs_to_the_recorded_strict_command() {
    let (full, churn, recorded): (u64, u64, Option<u64>) = kani::any();
    let identity = StrictChurn::from_hashes(full, churn).for_command(recorded.and_then(NonZeroU64::new));
    let expected = recorded.filter(|hash| *hash != 0 && *hash == full && *hash == churn);
    assert_eq!(identity.map(NonZeroU64::get), expected);
    kani::cover!(identity.is_some(), "ordinary full command certifies both argument hashes");
    kani::cover!(
        full != 0 && full == churn && recorded == Some(full ^ 1),
        "positional rename invalidates the certificate"
    );
}
