use bald_pe_msvc_ltcg::reuse::{Reuse, compare};

// A relocation in .data references the first of two external symbols.
// C2 can permute the slots during a copy of otherwise identical code.
fn object() -> Vec<u8> {
    let mut obj = vec![0u8; 114];
    obj[..4].copy_from_slice(&[0x64, 0x86, 1, 0]);
    obj[8] = 74;
    obj[12] = 2;
    obj[20..25].copy_from_slice(b".data");
    obj[36] = 4;
    obj[40] = 60;
    obj[44] = 64;
    obj[52] = 1;
    obj[56..60].copy_from_slice(&0xc0000040u32.to_le_bytes());
    obj[72] = 2;
    for (slot, name) in [(74, b'a'), (92, b'b')] {
        obj[slot] = name;
        obj[slot + 12] = 1;
        obj[slot + 16] = 2;
    }
    obj[110] = 4;
    obj
}

#[test]
fn unchanged_semantics_preserve_the_original_pair_only() {
    let old = object();
    let mut copied = old.clone();
    copied.swap(74, 92);
    assert_eq!(compare(&old, &copied, true), Reuse::Invalidate);
    copied[68] = 1;
    assert_eq!(compare(&old, &copied, true), Reuse::KeepPair);
    assert_eq!(compare(&old, &copied, false), Reuse::KeepPair);
    for offset in [60, 64, 72, 74, 82, 90, 92, 100] {
        let mut changed = copied.clone();
        changed[offset] ^= 1;
        assert_eq!(compare(&old, &changed, true), Reuse::Invalidate, "offset {offset}");
    }
}

#[test]
fn data_only_edits_can_share_an_ipdb_but_new_slots_or_code_cannot() {
    let mut old = object();
    let mut edited = old.clone();
    edited[60] = 42;
    assert_eq!(compare(&old, &edited, true), Reuse::UpdateObject);
    for offset in [0, 20, 56, 64, 72, 74, 82, 90] {
        let mut changed = edited.clone();
        changed[offset] ^= 1;
        assert_eq!(compare(&old, &changed, true), Reuse::Invalidate, "offset {offset}");
    }
    assert_eq!(compare(&old, &edited[..74], true), Reuse::Invalidate);
    for bytes in [&mut old, &mut edited] {
        bytes[20..25].copy_from_slice(b".text");
        bytes[56..60].copy_from_slice(&0x60000020u32.to_le_bytes());
    }
    assert_eq!(compare(&old, &edited, true), Reuse::Invalidate);
}

#[test]
fn moving_a_weak_target_preserves_its_binding_only_with_the_new_index() {
    let mut old = object();
    old.splice(110..110, [0; 36]);
    old[12] = 4;
    old[110..114].copy_from_slice(b"weak");
    old[126] = 105;
    old[127] = 1;
    old[132] = 3;
    let mut copied = old.clone();
    copied.swap(74, 92);
    copied[68] = 1;
    assert_eq!(compare(&old, &copied, true), Reuse::Invalidate);
    copied[128] = 1;
    assert_eq!(compare(&old, &copied, true), Reuse::KeepPair);
    copied[132] = 2;
    assert_eq!(compare(&old, &copied, true), Reuse::Invalidate);
}

#[test]
fn reordered_source_checksums_still_require_the_same_paths_and_hashes() {
    let mut old = vec![0u8; 96];
    old[..4].copy_from_slice(&[0x64, 0x86, 1, 0]);
    old[20..28].copy_from_slice(b".debug$S");
    old[36] = 36;
    old[40] = 60;
    old[60] = 4;
    old[64] = 0xf4;
    old[68] = 24;
    for start in [72, 84] {
        old[start] = start as u8;
        old[start + 4] = 4;
        old[start + 5] = 1;
        old[start + 6] = 42;
    }
    let mut copied = old.clone();
    copied[72..].rotate_left(12);
    assert_eq!(compare(&old, &copied, false), Reuse::KeepPair);
    for offset in [72, 76, 77, 78] {
        let mut edited = copied.clone();
        edited[offset] ^= 1;
        assert_eq!(compare(&old, &edited, false), Reuse::UpdateObject);
    }
}
