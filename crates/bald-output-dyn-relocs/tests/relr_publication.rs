//! Compare every loader visit and every payload byte to a fresh map.
//! The incremental path reopens the actual bytes committed by the prior
//! edit. Only the full-link path supports ELF32 and big-endian output.
#![cfg(not(kani))]

pub mod support;

use bald_elf_relr::{WordSize, encode};
use bald_elf_replace_elf::{Rela, Writes};
use bald_elf_replace_image::Image;
use bald_elf_replace_relr::{relatives, rewrite};
use bald_elf_replace_state::State;
use bald_elf_types::{Arch, R_X86_64_64, R_X86_64_RELATIVE as RELATIVE};
use bald_layout_records::relr::{EntrySize, RelrPass, ReservedTable, settle};
use bald_par::Par;
use std::collections::BTreeMap;
use support::image::{BASE, DYNAMIC, FIRST, METADATA, PAYLOAD, SECOND, SIZE, destination, fixture, table};

type Fields = BTreeMap<u64, u64>;

fn read(bytes: &[u8], big: bool) -> u64 {
    let mut value = 0;
    for (i, &byte) in bytes.iter().enumerate() {
        let power = if big { bytes.len() - 1 - i } else { i };
        value |= u64::from(byte) << (8 * power);
    }
    value
}

fn put(payload: &mut [u8], site: u64, value: u64, width: usize, big: bool) {
    let offset = (site - BASE) as usize;
    let field = &mut payload[offset..offset + width];
    if big {
        field.copy_from_slice(&value.to_be_bytes()[8 - width..]);
    } else {
        field.copy_from_slice(&value.to_le_bytes()[..width]);
    }
}

// A loader only knows the wire bytes. Counting visits independently
// also catches a repeated application at bias zero.
fn check_loader(wire: &[u8], payload: &[u8], fields: &Fields, width: usize, big: bool) {
    let mut sites = Vec::new();
    let mut cursor = 0u128;
    assert!(wire.len().is_multiple_of(width));
    for bytes in wire.chunks_exact(width) {
        let word = read(bytes, big);
        if word & 1 == 0 {
            sites.push(word);
            cursor = u128::from(word) + width as u128;
        } else {
            for bit in 1..width * 8 {
                if word & (1 << bit) != 0 {
                    sites.push(u64::try_from(cursor).unwrap());
                }
                cursor += width as u128;
            }
        }
    }
    assert!(sites.iter().eq(fields.keys()), "wrong loader visit order or multiplicity");
    for bias in [0, 1, 0x8000_0000_ffff_ffff, u64::MAX] {
        let mut loaded = payload.to_vec();
        for &site in &sites {
            let offset = (site - BASE) as usize;
            let addend = read(&loaded[offset..offset + width], big);
            put(&mut loaded, site, addend.wrapping_add(bias), width, big);
        }
        let mut expected = payload.to_vec();
        for (&site, &value) in fields {
            put(&mut expected, site, value.wrapping_add(bias), width, big);
        }
        assert!(loaded == expected, "wrong payload at bias {bias:#x}");
    }
}

// Consecutive dense runs start at different even residues. Fields never overlap.
fn address(i: u64, width: u64) -> u64 {
    BASE + i * width + 2 * (i / 128)
}

#[test]
#[allow(clippy::disallowed_methods, reason = "test entry point for the real endian conversion")]
fn retry_publishes_only_the_latest_placement_for_every_wire_format() {
    for (arch, class) in [(Arch::X86, WordSize::Four), (Arch::X86_64, WordSize::Eight)] {
        let size = EntrySize::of(arch);
        let w = size.bytes();
        let fields: Fields = (0..768).map(|i| (address(i, w), !i)).collect();
        let mut sites: Vec<_> = fields.keys().rev().flat_map(|&site| [site, site]).collect();
        let words = encode(&mut sites, class);
        let old: Vec<_> = words.iter().map(|&word| if word & 1 == 0 { word + w } else { word }).collect();
        let mut hint = 0;
        let first = ReservedTable { bytes: 0, words: old.as_slice() };
        assert!(matches!(settle(&mut hint, Some(first), size, true), RelrPass::Retry));
        assert_eq!(hint, w * words.len() as u64);
        let bytes = hint + 3 * w;
        let again = ReservedTable { bytes, words: old.as_slice() };
        assert!(matches!(settle(&mut hint, Some(again), size, false), RelrPass::Retry));
        assert_eq!(hint, bytes);
        let final_table = ReservedTable { bytes: hint, words: words.as_slice() };
        let RelrPass::Ready(table) = settle(&mut hint, Some(final_table), size, true) else { panic!("must fit") };
        let mut wire = vec![0xa5; bytes as usize];
        support::write_settled(arch, table, 0, bytes, &mut wire).unwrap();
        let width = w as usize;
        for big in [false, true] {
            if big {
                Par::enter(|par| bald_elf_byteorder::swap_words(par, &mut wire, width));
            }
            let mut payload = vec![0xa5; SIZE];
            for (&site, &value) in &fields {
                put(&mut payload, site, value, width, big);
            }
            check_loader(&wire, &payload, &fields, width, big);
        }
    }
}

fn relative(offset: u64, addend: i64) -> Rela {
    Rela { offset, sym: 0, kind: RELATIVE, addend }
}

fn check_publication(file: &[u8], fields: &Fields) {
    check_loader(table(file), &file[PAYLOAD..], fields, 8, false);
    let reopened = Image::parse(file, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
    let expected: Vec<_> = fields.iter().map(|(&site, &v)| relative(site, v as i64)).collect();
    assert_eq!(relatives(&reopened, RELATIVE), expected);
}

fn edits(round: u64) -> Vec<Rela> {
    if round % 7 == 6 {
        return Vec::new();
    }
    let mut batch = Vec::new();
    for i in (0..768u64).rev().filter(|i| (i + round) % 5 < 2) {
        let site = address(i, 8);
        let value = ((round << 32) | i) as i64;
        batch.push(relative(site, value));
        if i.is_multiple_of(17) {
            batch.push(relative(site + 1, -1));
            batch.push(Rela { kind: R_X86_64_64, ..relative(site, 2) });
            batch.push(Rela { sym: 1, ..relative(site, 3) });
            batch.push(relative(site, i64::MIN));
            batch.push(relative(site, !value));
        }
    }
    batch
}

fn transaction(par: &Par, file: &mut [u8], fields: &mut Fields, round: u64, batch: &[Rela]) {
    let gone = |site: u64| batch.is_empty() || (site / 8 + round).is_multiple_of(3);
    // Build the expected image without consulting any of the patch's
    // routing decisions, table offsets, lengths, or addend writes.
    let mut expected = file.to_vec();
    fields.retain(|&site, _| !gone(site));
    let mut unpacked = Vec::new();
    for &r in batch {
        if r.kind == RELATIVE && r.sym == 0 && r.offset.is_multiple_of(2) {
            fields.insert(r.offset, r.addend as u64);
            put(&mut expected[PAYLOAD..], r.offset, r.addend as u64, 8, false);
        } else {
            unpacked.push(r);
        }
    }
    let mut sites: Vec<_> = fields.keys().copied().collect();
    let words = encode(&mut sites, WordSize::Eight);
    let fresh = support::emit(Arch::X86_64, &words, words.len());
    let at = if round.is_multiple_of(2) { SECOND } else { FIRST };
    let address = METADATA + at as u64;
    let size = fresh.len() as u64;
    expected[at..at + fresh.len()].copy_from_slice(&fresh);
    expected[DYNAMIC + 8..DYNAMIC + 16].copy_from_slice(&address.to_le_bytes());
    expected[DYNAMIC + 24..DYNAMIC + 32].copy_from_slice(&size.to_le_bytes());

    let image = Image::parse(file, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
    let mut writes = Writes::default();
    // An earlier, unrelated queued write must survive both rejection paths.
    writes.put(512, vec![round as u8]);
    expected[512] = round as u8;
    let area = destination(at, fresh.len());
    let mut state = State { relr: area, ..State::default() };
    let mut unmapped = batch.to_vec();
    unmapped.push(relative(0x7000, -1));
    let mapping = rewrite(&image, &mut state, &gone, &unmapped, RELATIVE, true, &mut writes);
    assert_eq!(mapping.unwrap_err(), "a packed relocation is outside the file");
    assert_eq!(state.relr, area);
    assert_eq!(writes.bytes, [(512, vec![round as u8])]);
    if !fresh.is_empty() {
        let short = destination(at, fresh.len() - 1);
        state.relr = short;
        let space = rewrite(&image, &mut state, &gone, batch, RELATIVE, true, &mut writes);
        assert_eq!(space.unwrap_err(), "the packed relocations' room is full");
        assert_eq!(state.relr, short);
        assert_eq!(writes.bytes, [(512, vec![round as u8])]);
        state.relr = area;
    }
    let (other, extent) = rewrite(&image, &mut state, &gone, batch, RELATIVE, true, &mut writes).unwrap();
    assert_eq!(other, unpacked);
    assert_eq!(extent, Some((address, at as u64, size)));
    assert_eq!(state.relr.used(), size);
    drop(image);
    writes.store_in(par, file).unwrap();
    assert!(file == expected, "unexpected write or stale table in round {round}");
    check_publication(file, fields);
}

#[test]
#[allow(clippy::disallowed_methods, reason = "test entry point for the production write queue")]
fn padded_full_link_and_repeated_rewrites_match_fresh_publications() {
    let mut fields: Fields = (0..768).map(|i| (address(i, 8), u64::MAX - i)).collect();
    let mut sites: Vec<_> = fields.keys().rev().flat_map(|&site| [site, site]).collect();
    let words = encode(&mut sites, WordSize::Eight);
    let mut file = fixture(&support::emit(Arch::X86_64, &words, words.len() + 9));
    for (&site, &value) in &fields {
        put(&mut file[PAYLOAD..], site, value, 8, false);
    }
    check_publication(&file, &fields);
    Par::enter(|par| {
        for round in 0..24 {
            transaction(par, &mut file, &mut fields, round, &edits(round));
        }
    });
}

#[test]
fn malformed_tables_cannot_publish_any_partial_edit() {
    let mut writes = Writes::default();
    writes.put(512, vec![0x37]);
    let area = destination(SECOND, 16);
    let mut state = State { relr: area, ..State::default() };
    let edits = [relative(BASE + 8, -1)];
    for wire in [
        vec![0xff; 7],
        1u64.to_le_bytes().to_vec(),
        // A valid literal whose padding window ends exactly at 2^64.
        support::emit(Arch::X86_64, &[u64::MAX - 511], 2),
    ] {
        let file = fixture(&wire);
        let image = Image::parse(&file, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
        let result = rewrite(&image, &mut state, &|_| false, &edits, RELATIVE, true, &mut writes);
        assert_eq!(result.unwrap_err(), "the packed relocations are malformed");
        assert_eq!(state.relr, area);
        assert_eq!(writes.bytes, [(512, vec![0x37])]);
    }
    let file = fixture(&support::emit(Arch::X86_64, &[BASE], 2));
    let image = Image::parse(&file, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
    let (rest, extent) = rewrite(&image, &mut state, &|_| false, &edits, RELATIVE, true, &mut writes).unwrap();
    assert!(rest.is_empty());
    assert_eq!(extent, Some((area.vaddr(), area.offset(), 16)));
    assert_eq!(writes.bytes[0], (512, vec![0x37]));
    assert_eq!(writes.bytes.len(), 5);
}

#[test]
#[allow(clippy::disallowed_methods, reason = "test entry point for the production write queue")]
fn record_permutations_share_one_table_until_common_writes_erase_all_differences() {
    // Three collisions, including the very last slot of the bitmap.
    // All three sites survive the removal predicates in rounds 1 and 2.
    let [a, b, c] = [1, 4, 64].map(|i| BASE + i * 8);
    let rows = [
        relative(a, 1),
        relative(a, -1),
        relative(b, i64::MIN),
        relative(b, i64::MAX),
        relative(c, 0),
        relative(c, 256),
    ];
    let mut outcomes: [std::collections::BTreeSet<Vec<u8>>; 3] = Default::default();
    let wire = support::emit(Arch::X86_64, &[a, (1 << 63) | (1 << 3) | 1], 2);
    Par::enter(|par| {
        for mut rank in 0..720 {
            // Select each of the 6! possible orders exactly once.
            let mut permutation = rows;
            for len in (2..=rows.len()).rev() {
                permutation.swap(rank % len, len - 1);
                rank /= len;
            }
            let mut file = fixture(&[]);
            let mut fields = Fields::new();
            let first = [relative(a, 17)];
            let rest = [relative(b, -11), relative(c, 42)];
            for (round, batch) in [permutation.as_slice(), &first, &rest].into_iter().enumerate() {
                transaction(par, &mut file, &mut fields, round as u64, batch);
                assert_eq!(table(&file), wire);
                outcomes[round].insert(file.clone());
            }
        }
    });
    assert_eq!(outcomes.map(|images| images.len()), [8, 4, 1]);
}

// Realize equality in Convergence.exhausted. Force one more literal
// per growth pass, then keep moving the sites at fixed capacity while
// unrelated sections refuse. Even a tie must use the final placement.
#[test]
fn moving_placements_can_spend_the_entire_retry_bound() {
    for (arch, class) in [(Arch::X86, WordSize::Four), (Arch::X86_64, WordSize::Eight)] {
        let size = EntrySize::of(arch);
        let width = size.bytes();
        for cap in 0..=16u64 {
            for initial in 0..=16u64 {
                for refusals in 0..=16u64 {
                    let growth = cap.saturating_sub(initial);
                    let last = growth + refusals;
                    let mut hint = initial * width;
                    for pass in 0..=last {
                        let count = (initial + pass + 1).min(cap);
                        let sites: Vec<_> = (0..count).map(|i| 0x4000 + 4096 * i + 2 * pass).collect();
                        let mut input: Vec<_> = sites.iter().rev().flat_map(|&p| [p, p]).collect();
                        let words = encode(&mut input, class);
                        assert_eq!(words, sites);
                        let attempt = ReservedTable { bytes: hint, words: words.as_slice() };
                        let other_fit = pass < growth || pass == last;
                        let result = settle(&mut hint, Some(attempt), size, other_fit);
                        assert_eq!(hint, width * (initial + (pass + 1).min(growth)));
                        match result {
                            RelrPass::Retry => assert!(pass < last),
                            RelrPass::Ready(current) => {
                                assert_eq!(pass, last);
                                let mut out = vec![0xa5; hint as usize];
                                support::write_settled(arch, current, 0, hint, &mut out).unwrap();
                                let actual = out.chunks_exact(width as usize).map(|b| read(b, false));
                                assert!(
                                    actual.eq(sites
                                        .iter()
                                        .copied()
                                        .chain(std::iter::repeat_n(1, initial.saturating_sub(cap) as usize)))
                                );
                            }
                        }
                    }
                }
            }
        }
    }
}
