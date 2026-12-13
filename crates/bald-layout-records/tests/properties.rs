use bald_layout_records::GnuProperty;

#[test]
fn property_records_encode_payload_width_byte_order_and_padding() {
    let properties = [
        GnuProperty::empty(2),
        GnuProperty::wide(1, 0x1122334455667788),
        GnuProperty::pair(0xc0000001, 0x1122334455667788, 0x0807060504030201),
        GnuProperty::new(0xc0000002, 3),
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
                assert_eq!(word(&encoded[..4]), property.kind);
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
