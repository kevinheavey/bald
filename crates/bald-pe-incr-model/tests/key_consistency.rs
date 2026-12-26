use bald_binary_read::endian::{ByteOrder, Le};
use bald_coff::CoffObject;
use bald_pe_comdat::Comdat;
use bald_pe_incr_model::keys::{numbered, section_key, section_keys, selected_keys};
use bald_pe_write_types::InputSectionId;

#[test]
fn single_keys_match_complete_keys_for_arbitrary_forward_and_cyclic_associations() {
    let mut seed = 0x123456789abcdef0u64;
    for count in [0, 1, 2, 3, 16, 31, 64, 127] {
        let mut data = vec![0u8; 20 + count * 40];
        Le::put_at::<u16>(&mut data, 0, 0x8664u16);
        Le::put_at(&mut data, 2, count as u16);
        for i in 0..count {
            let name: &[u8] = [b".text".as_slice(), b".rdata", b".CRT$XLC", b".tls$M"][i % 4];
            data[20 + i * 40..20 + i * 40 + name.len()].copy_from_slice(name);
        }
        let object = CoffObject::parse("keys.obj", &data).unwrap();
        for _ in 0..64 {
            let roles: Vec<_> = (0..count)
                .map(|_| {
                    seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                    match seed >> 60 {
                        0..=3 => None,
                        4 => Some(Comdat::Discarded),
                        5..=7 => Some(Comdat::Leader {
                            key: bald_pe_comdat::Key::section(0),

                            selection: if seed & 1 == 0 {
                                bald_pe_comdat::LeaderMode::ANY
                            } else {
                                bald_pe_comdat::LeaderMode::NO_DUPLICATES
                            },
                        }),
                        _ => Some(Comdat::Associative {
                            parent: InputSectionId::from_usize_unchecked((seed >> 16) as usize % count),
                        }),
                    }
                })
                .collect();
            let keys = bald_test_support_par::par(|par| section_keys(par, &object, &roles));
            assert_eq!(keys.len(), count);
            let selected = (0..count).filter(|i| (seed >> (i % 64)) & 1 == 1);
            let subset = bald_test_support_par::par(|par| selected_keys(par, &object, &roles, selected.clone()));
            for index in selected {
                assert_eq!(subset[index], keys[index], "selected section {index}");
            }
            for (index, key) in keys.iter().enumerate() {
                let name = object.section_name_at(index);
                let ordinal = (0..index).filter(|&p| object.section_name_at(p) == name && numbered(roles[p])).count();
                assert_eq!(
                    bald_test_support_par::par(|par| section_key(par, &object, &roles, index, ordinal)),
                    *key,
                    "section {index}"
                );
            }
        }
    }
}

#[test]
fn numbered_keys_end_with_the_decimal_ordinal_at_width_boundaries() {
    let mut data = vec![0u8; 60];
    Le::put_at::<u16>(&mut data, 0, 0x8664u16);
    Le::put_at(&mut data, 2, 1u16);
    data[20..25].copy_from_slice(b".text");
    let object = CoffObject::parse("ordinal.obj", &data).unwrap();
    for ordinal in [0, 1, 9, 10, 99, 100, 999, 1000, 9999, 10000, u32::MAX as usize, usize::MAX] {
        let expected = format!(".text\0#{ordinal}").into_bytes();
        for roles in [[None], [Some(Comdat::Discarded)]] {
            assert_eq!(bald_test_support_par::par(|par| section_key(par, &object, &roles, 0, ordinal)), expected);
        }
    }
}
