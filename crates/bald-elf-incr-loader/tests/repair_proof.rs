//! Loader metadata for a cached x86-64 relative relocation.
#![cfg(kani)]
use bald_elf_incr_loader::{Site, repair};
use bald_elf_types::R_X86_64_RELATIVE;

#[kani::proof]
fn rela_repair_authenticates_the_row_and_replaces_only_its_addend() {
    // All placements within the image, including unaligned rows.
    let start: usize = kani::any();
    kani::assume(start <= 8);
    let mut image: [u8; 32] = kani::any();
    let address: u64 = kani::any();
    let site = Site { address: kani::any(), section: 0, ordinal: 0, row: Some(start as u64) };
    let (old, new): (u64, u64) = kani::any();
    let mut expected_row = [0u8; 24];
    expected_row[..8].copy_from_slice(&address.to_le_bytes());
    expected_row[8..16].copy_from_slice(&u64::from(R_X86_64_RELATIVE).to_le_bytes());
    expected_row[16..].copy_from_slice(&old.to_le_bytes());
    let authentic = site.address == address && address <= u64::MAX - 8 && image[start..start + 24] == expected_row;
    let result = repair(site, &image, address, old, new).map(bald_elf_incr_loader::Repair::metadata);
    assert_eq!(result.is_some(), authentic);
    if let Some(write) = result {
        assert_eq!(write.is_some(), old != new);
        let mut fresh = image;
        fresh[start + 16..start + 24].copy_from_slice(&new.to_le_bytes());
        if let Some((offset, value)) = write {
            assert_eq!(offset, (start + 16) as u64);
            assert_eq!(value, new);
            image[offset as usize..offset as usize + 8].copy_from_slice(&value.to_le_bytes());
        }
        assert_eq!(image, fresh);
        kani::cover!(write.is_some(), "changed RELA addend is written");
        kani::cover!(write.is_none(), "authenticated unchanged RELA addend needs no write");
    }
}

#[kani::proof]
fn rela_repair_requires_a_complete_row_at_the_recorded_offset() {
    let offset: u64 = kani::any();
    let length: usize = kani::any();
    let mut image = [0; 32];
    kani::assume(length <= image.len());
    let end = u128::from(offset) + 24;
    let fits = end <= length as u128;
    if fits {
        // An otherwise valid row isolates the offset and truncation checks.
        let info = offset as usize + 8;
        image[info..info + 8].copy_from_slice(&u64::from(R_X86_64_RELATIVE).to_le_bytes());
    }
    let site = Site { address: 0, section: 0, ordinal: 0, row: Some(offset) };
    let new: u64 = kani::any();
    let result = repair(site, &image[..length], 0, 0, new).map(bald_elf_incr_loader::Repair::metadata);
    if fits {
        assert_eq!(result, Some((new != 0).then_some((offset + 16, new))));
    } else {
        assert_eq!(result, None);
    }
}

#[kani::proof]
fn packed_sites_need_only_a_valid_matching_image_address() {
    let site = Site { address: kani::any(), section: 0, ordinal: 0, row: None };
    let address: u64 = kani::any();
    let expected = (site.address == address && u128::from(address) + 8 <= u128::from(u64::MAX)).then_some(None);
    assert_eq!(
        repair(site, &[], address, kani::any(), kani::any()).map(bald_elf_incr_loader::Repair::metadata),
        expected
    );
}
