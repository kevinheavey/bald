use bald_cache_output_identity::CacheOutputIdentity;
use bald_input_cache_format::CacheHeader;

#[test]
fn root_and_output_commit_marker_have_disjoint_wire_fields() {
    let root = CacheHeader::code_root_patch(bald_input_cache_format::CodeRoot::state_map([0xa9; 16]));
    let identity = CacheHeader::output_identity_patch(CacheOutputIdentity::default());
    assert_eq!(identity.bytes().len(), 80);
    assert_eq!(identity.offset() + identity.bytes().len(), root.offset());
    let ledger = CacheHeader::elf_state_patch(std::num::NonZeroU128::MIN);
    assert_eq!(root.offset() + root.bytes().len(), ledger.offset());
    assert_eq!(ledger.offset() + ledger.bytes().len(), CacheHeader::PREFIX_LEN);
}
