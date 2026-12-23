//! Discarded i386 locals: GNU clears the field; LLD preserves the input addend.
use anyhow::Result;
use bald_coff_types::Reloc;
use bald_pe_output_field::{
    Failure,
    discarded::{self, Erased},
};

/// What GNU ld leaves in a discarded field of `section`. A pair of zeros ends
/// a DWARF 4 range list, hiding the functions listed after a discarded one, so
/// there GNU ld writes ones: an empty range.
fn erased(section: &[u8]) -> Erased {
    if matches!(section, b".debug_ranges" | b".zdebug_ranges") { Erased::Range } else { Erased::Zero }
}

/// `gnu`: in a GNU-style link, the name of the section holding the field.
#[cold]
pub fn field(
    bytes: &mut [u8],
    relocation: Reloc,
    machine: u16,
    gnu: Option<&[u8]>,
    unloaded: bool,
    site: u64,
    base: &mut Vec<(u64, u16)>,
) -> Result<()> {
    let (at, kind) = (relocation.virtual_address as usize, relocation.rtype);
    discarded::clear(bytes, at, machine, kind, gnu.map(erased), unloaded, site, base).map_err(|failure| {
        if let Failure::Outside(width) = failure {
            return bald_pe_write_reloc::outside(at, width, bytes.len());
        }
        if machine == bald_coff_types::IMAGE_FILE_MACHINE_I386 {
            return bald_error::unsupported(format!("unsupported i386 relocation type {kind:#x}"));
        }
        bald_error::unsupported("unsupported discarded PE address relocation")
    })
}

#[cfg(test)]
mod tests {
    use super::field;
    use bald_coff_types::{Reloc, SymbolId};

    #[test]
    fn discarded_fields_preserve_lld_addends_and_gnu_loader_policy() {
        for (kind, width, base_kind) in
            [(6, 4, Some(3)), (7, 4, None), (20, 4, None), (10, 2, Some(2)), (11, 4, Some(3))]
        {
            for gnu in [false, true] {
                for unloaded in [false, true] {
                    let relocation =
                        Reloc { virtual_address: 2, symbol: SymbolId::from_usize_unchecked(0), rtype: kind };
                    let mut bytes = [0xa5; 8];
                    let mut bases = vec![];
                    field(
                        &mut bytes,
                        relocation,
                        bald_coff_types::IMAGE_FILE_MACHINE_I386,
                        gnu.then_some(b".debug_info"),
                        unloaded,
                        0x1234,
                        &mut bases,
                    )
                    .unwrap();
                    assert_eq!(&bytes[..2], &[0xa5; 2]);
                    assert_eq!(&bytes[2 + width..], &[0xa5; 8][2 + width..]);
                    assert!(bytes[2..2 + width].iter().all(|&b| b == if gnu { 0 } else { 0xa5 }));
                    assert_eq!(
                        bases,
                        base_kind.filter(|_| gnu && !unloaded).map(|kind| vec![(0x1234, kind)]).unwrap_or_default()
                    );
                }
            }
        }
    }

    #[test]
    fn discarded_non_i386_addresses_keep_personality_tombstones_and_bounds() {
        for (machine, kind, width) in
            [(0x8664, 1, 8), (0xaa64, 14, 8), (0x8664, 2, 4), (0xaa64, 1, 4), (0x8664, 10, 2), (0xaa64, 13, 2)]
        {
            for gnu in [false, true] {
                let reloc = Reloc { virtual_address: 1, symbol: SymbolId::from_usize_unchecked(0), rtype: kind };
                let mut bytes = [0xa5; 10];
                let mut base = vec![];
                field(&mut bytes, reloc, machine, gnu.then_some(b".debug_info"), true, 0, &mut base).unwrap();
                assert_eq!(bytes[0], 0xa5);
                assert_eq!(bytes[width + 1], 0xa5);
                assert!(bytes[1..width + 1].iter().all(|&b| b == if gnu { 0 } else { 0xa5 }));
                assert!(base.is_empty());
                assert!(
                    field(&mut bytes[..width], reloc, machine, gnu.then_some(b".debug_info"), true, 0, &mut base)
                        .is_err()
                );
            }
        }
    }

    #[test]
    fn malformed_discarded_fields_still_fail_without_modifying_bytes() {
        for gnu in [false, true] {
            for kind in [6, 7, 20, 10, 11, 0xffff] {
                let mut bytes = [0xa5; 3];
                let mut bases = vec![];
                let relocation = Reloc { virtual_address: 2, symbol: SymbolId::from_usize_unchecked(0), rtype: kind };
                assert!(
                    field(
                        &mut bytes,
                        relocation,
                        bald_coff_types::IMAGE_FILE_MACHINE_I386,
                        gnu.then_some(b".debug_info"),
                        false,
                        0,
                        &mut bases
                    )
                    .is_err()
                );
                assert_eq!(bytes, [0xa5; 3]);
                assert!(bases.is_empty());
            }
            let relocation = Reloc { virtual_address: u32::MAX, symbol: SymbolId::from_usize_unchecked(0), rtype: 0 };
            assert!(
                field(
                    &mut [],
                    relocation,
                    bald_coff_types::IMAGE_FILE_MACHINE_I386,
                    gnu.then_some(b".debug_info"),
                    false,
                    0,
                    &mut vec![]
                )
                .is_ok()
            );
        }
    }

    #[test]
    fn a_discarded_range_does_not_end_its_list() {
        use bald_coff_types::{IMAGE_FILE_MACHINE_AMD64, IMAGE_FILE_MACHINE_ARM64, IMAGE_FILE_MACHINE_I386};
        for (machine, rtype, width) in
            [(IMAGE_FILE_MACHINE_AMD64, 1, 8), (IMAGE_FILE_MACHINE_ARM64, 14, 8), (IMAGE_FILE_MACHINE_I386, 6, 4)]
        {
            let reloc = Reloc { virtual_address: 0, symbol: SymbolId::from_usize_unchecked(0), rtype };
            let mut bytes = [0xa5; 8];
            field(&mut bytes, reloc, machine, Some(b".debug_ranges"), true, 0, &mut vec![]).unwrap();
            assert_eq!(bytes[..width], [1, 0, 0, 0, 0, 0, 0, 0][..width]);
        }
    }
}
