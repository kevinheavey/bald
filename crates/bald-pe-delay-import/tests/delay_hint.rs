use bald_pe_delay_import as delay;
use bald_pe_import::Needed;

/// LLD's `DelayLoadContents::create` writes every delay-import hint as 0,
/// whatever the import library's ordinal hint.
#[test]
fn delay_load_hint_name_entries_have_hint_zero() {
    let needed = vec![Needed {
        dll: "d.dll".to_owned().into(),
        symbol: "f".to_owned().into(),
        name: "f".to_owned().into(),
        hint: 7,
        by_ordinal: false,
    }];
    let plan = delay::plan::<false, false>(&needed).unwrap();
    let data_rva = 0x200000;
    let written = delay::write(&plan, (0x1000, 0x100000), data_rva, 0x300000, 0x10000000, 0x400000).unwrap();
    // The hint/name entry: a 2-byte hint, then "f" and its terminator.
    assert!(!written.data.windows(4).any(|w| w == [7, 0, b'f', 0]), "delay-load hint must be 0, not the ordinal hint");
    assert!(written.data.windows(4).any(|w| w == [0, 0, b'f', 0]));
}

/// link.exe's `/DELAY:UNLOAD` (LLD #40927): each descriptor names an unload
/// IAT in the read-only data, a relocated copy of the delay IAT.
#[test]
fn delay_unload_copies_the_iat() {
    let needed: Vec<_> = ["f", "g"]
        .into_iter()
        .map(|name| Needed {
            dll: "d.dll".to_owned().into(),
            symbol: name.to_owned().into(),
            name: name.to_owned().into(),
            hint: 0,
            by_ordinal: false,
        })
        .collect();
    let plain = delay::plan::<false, false>(&needed).unwrap();
    let plan = delay::plan::<false, false>(&needed).unwrap().with_unload().unwrap();
    assert_eq!(plan.size, plain.size.next_multiple_of(8) + 24);
    let (data_rva, writable_rva) = (0x1000, 0x2000);
    let written = delay::write(&plan, (data_rva, writable_rva), 0x3000, 0x4000, 0x1_4000_0000, 0x5000).unwrap();
    let unload = u32::from_le_bytes(written.data[24..28].try_into().unwrap()) as usize - data_rva as usize;
    let iat = u32::from_le_bytes(written.data[12..16].try_into().unwrap()) as usize - writable_rva as usize;
    assert_eq!(written.data[unload..unload + 24], written.writable[iat..iat + 24]);
    for slot in [0, 8] {
        assert!(written.base_relocations.contains(&(data_rva + (unload + slot) as u64, 10)));
    }
    let without = delay::write(&plain, (data_rva, writable_rva), 0x3000, 0x4000, 0x1_4000_0000, 0x5000).unwrap();
    assert_eq!(without.data[24..28], [0; 4]);
}
