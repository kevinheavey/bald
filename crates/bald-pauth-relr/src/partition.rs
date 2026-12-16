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

// Keep the fixture traversal out of the unwinding bound. Neither the
// encoder nor the table writer needs more than two visits per loop.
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

#[cfg(not(kani))]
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

#[cfg(not(kani))]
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

#[cfg(kani)]
mod proofs {
    use super::{BASE, State, check_rela, evaluate, records, retry};

    // As in the three-site encoder proof, exclude allocator growth and
    // require every push into either vector to fit within three slots.
    #[allow(dead_code, reason = "called through kani::stub")]
    fn empty<T>() -> Vec<T> {
        Vec::with_capacity(3)
    }

    #[allow(dead_code, reason = "called through kani::stub")]
    fn reserved_push<T, A: std::alloc::Allocator>(words: &mut Vec<T, A>, word: T) {
        assert!(words.push_within_capacity(word).is_ok());
    }

    // The duplicate data pair precedes the GOT for every partition. Assert
    // this at the encoder boundary so the three-element sort is an identity.
    #[allow(dead_code, reason = "called through kani::stub")]
    fn ordered<T: Ord>(sites: &mut [T]) {
        assert!(sites.len() <= 3);
        assert!(sites.len() < 2 || sites[0] <= sites[1]);
        assert!(sites.len() < 3 || sites[1] <= sites[2]);
    }

    #[allow(dead_code, reason = "called through kani::stub")]
    fn unexpected_error(_: &mut anyhow::Error) {
        panic!("valid authentication record rejected")
    }

    #[allow(dead_code, reason = "called through kani::stub")]
    fn unexpected_trace(_: &std::backtrace::Backtrace, _: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        panic!("unexpected diagnostic")
    }

    #[allow(dead_code, reason = "called through kani::stub")]
    fn unexpected_format(_: std::fmt::Arguments<'_>) -> String {
        panic!("unexpected diagnostic")
    }

    #[kani::proof]
    #[kani::solver(minisat)]
    #[kani::unwind(3)]
    #[kani::stub(std::vec::Vec::new, empty)]
    #[kani::stub(std::vec::Vec::push, reserved_push)]
    #[kani::stub(<[u64]>::sort_unstable, ordered)]
    #[kani::stub(std::fmt::format, unexpected_format)]
    #[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
    #[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_error)]
    #[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, unexpected_trace)]
    fn shrink_forces_rela_even_after_rebound() {
        let value = i64::from(kani::any::<i32>());
        let start = records(value, 0, 0, BASE + 8);
        let first = evaluate(&State::default(), start);
        assert!(first.packed == 3 && first.words.len() == 2);
        let (hints, settled) = State::default().next_hints(0, first.words.len() as u64 * 8, first.packed);
        assert!(!settled);
        let pending = retry(hints);
        let outside = if kani::any() { 2_147_483_648 } else { -2_147_483_649 };
        let second = evaluate(&pending, records(outside, 0, 0, BASE + 8));
        assert!(second.packed == 1 && second.words.len() == 1);
        let (fallback, settled) = pending.next_hints(hints.bytes, second.words.len() as u64 * 8, second.packed);
        assert!(!settled && fallback.fallback && fallback.bytes == 0 && fallback.packed == 0);
        let final_state = retry(fallback);
        let rebound = evaluate(&final_state, start);
        assert!(rebound.packed == 0 && rebound.words.is_empty());
        let (last, settled) = final_state.next_hints(fallback.bytes, rebound.words.len() as u64 * 8, rebound.packed);
        assert!(settled && last == fallback);
        check_rela(&final_state, start, value, 0);
        kani::cover!(outside > 0, "upper overflow causes permanent fallback");
        kani::cover!(outside < 0, "lower overflow causes permanent fallback");
    }

    #[kani::proof]
    #[kani::solver(minisat)]
    #[kani::unwind(3)]
    #[kani::stub(std::vec::Vec::new, empty)]
    #[kani::stub(std::vec::Vec::push, reserved_push)]
    #[kani::stub(<[u64]>::sort_unstable, ordered)]
    #[kani::stub(std::fmt::format, unexpected_format)]
    #[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
    #[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_error)]
    #[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, unexpected_trace)]
    fn auth_partition_survives_equal_size_relayout() {
        let (data, got): (i64, i64) = kani::any();
        super::joined(data, kani::any(), got, kani::any(), kani::any());
        kani::cover!(data == -2_147_483_648 && got == 2_147_483_647, "signed limits share one bitmap");
        kani::cover!(data == -2_147_483_649 && got == 2_147_483_648, "both rejected by one");
        kani::cover!(super::fits(data) && !super::fits(got), "two packed records, one site");
        kani::cover!(!super::fits(data) && super::fits(got), "only GOT packed");
    }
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
