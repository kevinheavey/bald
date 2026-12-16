use bald_layout_records::GnuProperty;

#[test]
fn property_records_encode_payload_width_byte_order_and_padding() {
    let properties = [
        GnuProperty::NO_COPY_ON_PROTECTED,
        GnuProperty::stack(0x1122334455667788, false),
        GnuProperty::aarch64_pauth(0x1122334455667788, 0x0807060504030201),
        GnuProperty::word(0xc0000002, 3).unwrap(),
    ];
    for elf32 in [false, true] {
        for big in [false, true] {
            for property in properties {
                let mut encoded = vec![0xff; property.encoded_size(elf32) as usize];
                property.encode_into(&mut encoded, big);
                let word = |bytes: &[u8]| {
                    if big {
                        u32::from_be_bytes(bytes.try_into().unwrap())
                    } else {
                        u32::from_le_bytes(bytes.try_into().unwrap())
                    }
                };
                assert_eq!(word(&encoded[..4]), property.kind());
                assert_eq!(word(&encoded[4..8]), property.payload_size());
                if property.payload_size() >= 8 {
                    let value = if big {
                        u64::from_be_bytes(encoded[8..16].try_into().unwrap())
                    } else {
                        u64::from_le_bytes(encoded[8..16].try_into().unwrap())
                    };
                    assert_eq!(value, 0x1122334455667788);
                    if property.payload_size() == 16 {
                        let (_, tail) = property.words().unwrap();
                        assert_eq!(tail, 0x0807060504030201);
                        assert_eq!(encoded[16..], if big { tail.to_be_bytes() } else { tail.to_le_bytes() });
                    }
                } else if property.payload_size() == 4 {
                    assert_eq!(word(&encoded[8..12]), 3);
                }
                assert!(encoded[8 + property.payload_size() as usize..].iter().all(|&byte| byte == 0));
            }
        }
    }
}

#[test]
fn veneer_section_distinguishes_zero_last_and_absent() {
    assert_eq!(size_of::<bald_layout_records::Veneer>(), 24);
    let inferred = bald_layout_records::Veneer::new(8, 16);
    assert_eq!(inferred.section(), None);
    for id in [0, u32::MAX - 1].map(bald_layout_merge_types::OutputSectionId::from_u32) {
        assert_eq!(inferred.in_section(id).section(), Some(id));
    }
}

#[test]
#[should_panic(expected = "veneer section index")]
fn explicit_section_cannot_alias_the_absent_marker() {
    bald_layout_records::Veneer::new(8, 16)
        .in_section(bald_layout_merge_types::OutputSectionId::from_u32(u32::MAX))
        .section()
        .unwrap();
}

#[test]
fn generic_property_kinds_keep_their_payload_and_target_specific_kinds_can_overlap() {
    for kind in 1..=3 {
        assert!(GnuProperty::word(kind, 0).is_none());
    }
    let arm = GnuProperty::aarch64_pauth(5, 6);
    let x86 = GnuProperty::word(0xc000_0001, 7).unwrap();
    assert_eq!(arm.kind(), x86.kind());
    assert_eq!((arm.payload_size(), arm.words()), (16, Some((5, 6))));
    assert_eq!((x86.payload_size(), x86.words()), (4, None));
    assert_eq!(GnuProperty::MEMORY_SEAL.kind(), 3);
    assert_eq!(GnuProperty::NO_COPY_ON_PROTECTED.kind(), 2);
    assert!(GnuProperty::stack(0, false) < GnuProperty::NO_COPY_ON_PROTECTED);
    assert!(GnuProperty::NO_COPY_ON_PROTECTED < GnuProperty::MEMORY_SEAL);
}
