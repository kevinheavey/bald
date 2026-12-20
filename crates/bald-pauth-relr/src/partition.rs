//! Start at the evaluated records passed to the AUTH planning and patch
//! visitors. Two inputs own the same place with identical payloads.
use super::{Plan, Site, collect};
use bald_aarch64_auth_relr::{Hints, State};
use bald_aarch64_pauth::R_AARCH64_AUTH_RELATIVE;
use bald_elf_abi::Rela;
use bald_layout_merge_types::OutputSectionId;
use bald_layout_types::DynsymMap;
use bald_pauth_data::{Kind, Record};

const BASE: u64 = 0x1000;

fn records(value: i64, data_word: u64, got_addend: i64, got_address: u64) -> [Site; 3] {
    let data = Site::Data(Record::placed(Kind::Relative, BASE, 8, value as u64, data_word, 8));
    let record = Rela { r_offset: got_address, r_info: u64::from(R_AARCH64_AUTH_RELATIVE), r_addend: got_addend };
    [data, data, Site::Got { record, backed: true }]
}

fn each([first, duplicate, got]: [Site; 3], mut f: impl FnMut(Site)) {
    f(first);
    f(duplicate);
    f(got);
}

fn evaluate(state: &State, sites: [Site; 3]) -> Plan {
    collect(state.fallback, |addresses| {
        each(sites, |site| addresses.push(site).unwrap());
        Ok(())
    })
    .unwrap()
}

fn retry(hints: Hints) -> State {
    State::reserve(hints, |bytes| {
        assert!(bytes == 8 || bytes == 16);
        OutputSectionId::from_u32(0)
    })
}

fn fits(value: i64) -> bool {
    (-2_147_483_648..=2_147_483_647).contains(&value)
}

fn check_rela(state: &State, sites: [Site; 3], value: i64, got_addend: i64) {
    let mut retained = 0;
    each(sites, |site| match site {
        Site::Data(record) => {
            let rela = record.remaining_relocation(&DynsymMap::Dense(Vec::new()), state.active()).unwrap();
            assert_eq!(rela.is_some(), state.fallback || !fits(value));
            if let Some(r) = rela {
                assert!(r.r_offset == BASE && r.r_info == 1041 && r.r_addend == value);
                retained += 1;
            }
        }
        Site::Got { record, backed } => {
            let packed = bald_aarch64_pauth_got::packed(state.active() && backed, record);
            assert_eq!(!packed, state.fallback || !fits(got_addend));
            retained += u64::from(!packed);
        }
    });
    assert_eq!(retained + state.packed, 3);
    assert_eq!(super::remaining_rela(3 * 24, state.packed).unwrap(), retained * 24);
}

fn read(image: &[u8], at: usize, big: bool) -> u64 {
    let bytes = image[at..at + 8].try_into().unwrap();
    if big { u64::from_be_bytes(bytes) } else { u64::from_le_bytes(bytes) }
}

fn joined(value: i64, data_word: u64, got_addend: i64, got_word: u64, big: bool) {
    // Relayout moves the GOT by one slot without changing the table size.
    let initial = State::default();
    let first = evaluate(&initial, records(value, data_word, got_addend, BASE + 8));
    let (hints, _) = initial.next_hints(0, first.words.len() as u64 * 8, first.packed);
    let state = retry(hints);
    let sites = records(value, data_word, got_addend, BASE + 16);
    let plan = evaluate(&state, sites);
    let (_, settled) = state.next_hints(hints.bytes, plan.words.len() as u64 * 8, plan.packed);
    let data = fits(value);
    let got = fits(got_addend);
    assert!(settled && !state.fallback);
    assert_eq!(plan.packed, 2 * u64::from(data) + u64::from(got));
    assert_eq!(state.active(), data || got);
    assert_eq!(hints.bytes, 8 * (u64::from(data) + u64::from(got)));
    assert_eq!(hints.bytes, plan.words.len() as u64 * 8);
    check_rela(&state, sites, value, got_addend);

    let mut image = [0xa5; 48];
    image[8..16].copy_from_slice(&if big { data_word.to_be_bytes() } else { data_word.to_le_bytes() });
    image[24..32].copy_from_slice(&if big { got_word.to_be_bytes() } else { got_word.to_le_bytes() });
    if state.active() {
        super::write_table(&mut image, bald_address_domains::FileOffset::new(32), hints.bytes, &plan.words, big)
            .unwrap();
        let mut patched = 0;
        each(sites, |site| {
            patched += u64::from(super::patch(&mut image, site, |address| Ok(8 + (address - BASE)), big).unwrap());
        });
        assert_eq!(patched, state.packed);
    }
    let untouched = 0xa5a5_a5a5_a5a5_a5a5;
    assert_eq!(read(&image, 0, big), untouched);
    assert_eq!(read(&image, 16, big), untouched);
    // For exactly two distinct sites, the only second entry is the
    // bitmap selecting the second slot after the data address.
    let literal = if data {
        BASE
    } else if got {
        BASE + 16
    } else {
        untouched
    };
    assert_eq!(read(&image, 32, big), literal);
    assert_eq!(read(&image, 40, big), if data && got { 5 } else { untouched });
    let signed = |word: u64, addend: i64, packed: bool, old: u64| {
        assert_eq!(word >> 32, old >> 32);
        if packed {
            assert_eq!(i64::from(word as i32), addend);
        } else {
            assert_eq!(word, old);
        }
    };
    signed(read(&image, 8, big), value, data, data_word);
    signed(read(&image, 24, big), got_addend, got, got_word);
}

#[test]
fn signed_limits_preserve_the_schema_and_update_the_bitmap() {
    let limits = [-2_147_483_649, -2_147_483_648, -1, 0, 2_147_483_647, 2_147_483_648];
    for data in limits {
        for got in limits {
            for big in [false, true] {
                joined(data, 0x8123_4567_dead_beef, got, 0xa000_0000_0123_4567, big);
            }
        }
    }
}

#[test]
fn ineligible_sites_keep_rela_and_do_not_touch_the_image() {
    let [_, _, Site::Got { record, .. }] = records(1, 0, 0, BASE + 8) else { unreachable!() };
    let mut image = [0x5a; 32];
    let mut unchanged = |site: Site| {
        assert!(site.address().is_none());
        assert!(!super::patch(&mut image, site, |_| panic!("unexpected GOT write"), false).unwrap());
    };
    for (kind, address, alignment) in
        [(Kind::Absolute, BASE, 8), (Kind::Relative, BASE, 1), (Kind::Relative, BASE + 1, 8)]
    {
        let record = Record::placed(kind, address, 8, 1, 0, alignment);
        assert!(record.remaining_relocation(&DynsymMap::default(), true).unwrap().is_some());
        unchanged(Site::Data(record));
    }
    unchanged(Site::Got { record, backed: false });
    unchanged(Site::Got { record: Rela { r_info: 580, ..record }, backed: true });
    unchanged(Site::Got { record: Rela { r_offset: BASE + 9, ..record }, backed: true });
    assert_eq!(image, [0x5a; 32]);
}

#[test]
fn table_rejects_invalid_reservations_before_the_first_store() {
    use bald_address_domains::FileOffset;
    let mut bytes = [0xa5; 16];
    for (at, size, words) in [(1, 16, &[2][..]), (0, 7, &[2]), (u64::MAX - 4, 8, &[2]), (0, 16, &[2, 4, 6])] {
        assert!(super::write_table(&mut bytes, FileOffset::new(at), size, words, false).is_err());
        assert_eq!(bytes, [0xa5; 16]);
    }
    super::write_table(&mut bytes, FileOffset::new(u64::MAX), 0, &[], false).unwrap();
    assert_eq!(bytes, [0xa5; 16]);
}
