use super::{Area, Bitmap, DT_RELR, DT_RELRSZ, Dynamic, Rela, Table, Writes, decode};
use bald_elf_replace_elf::Dyn;
use bald_elf_types::R_X86_64_RELATIVE as RELATIVE;

#[kani::proof]
fn a_bitmap_advances_exactly_one_representable_window() {
    let before: u64 = kani::any();
    let entry: u64 = kani::any();
    let mut cursor = before;
    let bitmap = Bitmap::take(&mut cursor, entry);
    let end = u128::from(before) + 63 * 8;
    assert_eq!(bitmap.is_some(), end <= u128::from(u64::MAX));
    if let Some(bitmap) = bitmap {
        assert_eq!(bitmap.base, before);
        assert_eq!(bitmap.bits, entry >> 1);
        assert_eq!(u128::from(cursor), end);
    } else {
        assert_eq!(cursor, before);
    }
}

#[kani::proof]
fn each_step_yields_the_first_remaining_slot_and_preserves_every_other_bit() {
    let base: u64 = kani::any();
    kani::assume(base <= u64::MAX - 63 * 8);
    let entry: u64 = kani::any();
    let mut cursor = base;
    let mut bitmap = Bitmap::take(&mut cursor, entry).unwrap();
    let before = bitmap.bits;
    let next = bitmap.next();
    assert_eq!(next.is_some(), before != 0);
    if let Some(place) = next {
        assert!(place >= base && place < base + 63 * 8);
        let delta = place - base;
        assert_eq!(delta % 8, 0);
        let bit = 1u64 << (delta / 8);
        assert_ne!(before & bit, 0);
        assert_eq!(before & (bit - 1), 0);
        assert_eq!(bitmap.bits, before ^ bit);
    } else {
        assert_eq!(bitmap.bits, 0);
    }
    assert_eq!(bitmap.base, base);
}

#[kani::proof]
#[kani::unwind(4)]
fn a_direct_entry_followed_by_padding_and_one_selected_slot() {
    let start = 0x1002u64; // A direct entry need only be even.
    let slot: u8 = kani::any();
    kani::assume(slot < 63);
    let mut table = [0; 24];
    table[..8].copy_from_slice(&start.to_le_bytes());
    table[8..16].copy_from_slice(&1u64.to_le_bytes());
    table[16..].copy_from_slice(&(1 | (2u64 << slot)).to_le_bytes());
    let places = decode(&table).unwrap();
    assert_eq!(places.len(), 2);
    assert_eq!(places[0], start);
    assert_eq!(places[1], start + (64 + u64::from(slot)) * 8);
}

#[kani::proof]
#[kani::unwind(3)]
fn an_incomplete_word_or_leading_bitmap_is_rejected() {
    let mut table: [u8; 8] = kani::any();
    table[0] |= 1;
    let len = usize::from(kani::any::<u8>());
    kani::assume((1..=8).contains(&len));
    assert!(decode(&table[..len]).is_none());
}

// Exclude allocator growth in the encoder and reader. Prove that the
// two slots reserved for the encoder and the reader's own capacity suffice.
#[allow(dead_code, reason = "called through kani::stub")]
fn empty<T>() -> Vec<T> {
    Vec::with_capacity(2)
}

#[allow(dead_code, reason = "called through kani::stub")]
fn reserved_push<T, A: std::alloc::Allocator>(words: &mut Vec<T, A>, word: T) {
    assert!(words.push_within_capacity(word).is_ok());
}

// Use ELF1's exact postcondition for two even sites, with the writer's
// optional padding word. The incremental reader needs an exclusive
// cursor even when the padding names no additional sites.
#[kani::proof]
#[kani::stub(std::vec::Vec::push, reserved_push)]
#[kani::unwind(3)]
fn encoded_pair_is_readable_exactly_when_all_cursors_fit() {
    let (first, last): (u64, u64) = kani::any();
    kani::assume(first <= last && (first | last) & 1 == 0);
    let pad: bool = kani::any();
    let delta = last - first;
    let bitmap = delta != 0 && delta.is_multiple_of(8) && delta <= 63 * 8;
    let end = if bitmap { u128::from(first) + 64 * 8 } else { u128::from(last) + 8 };
    let fits = end + u128::from(pad) * 63 * 8 <= u128::from(u64::MAX);

    let second = if delta == 0 {
        1
    } else if bitmap {
        1 | (1 << (delta / 8))
    } else {
        last
    };
    let table = [first.to_le_bytes(), second.to_le_bytes(), 1u64.to_le_bytes()];
    // Keep each allocation size concrete for the verifier.
    let decoded = match (delta == 0, pad) {
        (true, false) => decode(&table[0]),
        (true, true) | (false, false) => decode(table[..2].as_flattened()),
        (false, true) => decode(table.as_flattened()),
    };
    assert_eq!(decoded.is_some(), fits);
    if let Some(sites) = decoded {
        assert_eq!(sites.len(), 1 + usize::from(first != last));
        assert_eq!(sites[0], first);
        assert_eq!(*sites.last().unwrap(), last);
    }
    kani::cover!(fits && bitmap && pad, "bitmap followed by padding");
    kani::cover!(!fits && end <= u128::from(u64::MAX), "only padding overflows");
    kani::cover!(!fits && !pad && bitmap, "bitmap cursor overflows");
    kani::cover!(!fits && !pad && first == last, "direct cursor overflows");
}

const BASE: u64 = 0x1000;
const A: u64 = BASE + 288;
const B: u64 = A + 8;
const C: u64 = B + 8;
const DEST: Area = Area::new(BASE + 264, 264, 0, 16).unwrap();

fn tags(address: u64) -> super::Tags {
    let dynamic = Dynamic {
        entries: vec![
            (176, Dyn { tag: DT_RELR as u64, value: address }),
            (192, Dyn { tag: DT_RELRSZ as u64, value: 16 }),
        ],
    };
    super::Tags::read(&dynamic).unwrap().0
}

fn expect_word(writes: &mut Writes, offset: u64, value: u64) {
    let (at, bytes) = writes.bytes.pop().unwrap();
    assert_eq!(at, offset);
    assert_eq!(u64::from_le_bytes(bytes.as_slice().try_into().unwrap()), value);
}

// Check both dynamic entries and the addend at the mapped file offset.
// Compare every output byte before decoding an equal fixed-size table.
// This keeps the next edit's input length concrete for the verifier.
fn pair(mut writes: Writes, inserted: Rela, first: u64, last: u64) -> Vec<u64> {
    let (at, bytes) = writes.bytes.pop().unwrap();
    assert_eq!(at, DEST.offset());
    assert_eq!(bytes.len(), 16);
    let bitmap = 1u64 | (1 << ((last - first) / 8));
    assert_eq!(u64::from_le_bytes(bytes[..8].try_into().unwrap()), first);
    assert_eq!(u64::from_le_bytes(bytes[8..].try_into().unwrap()), bitmap);
    let words = [first.to_le_bytes(), bitmap.to_le_bytes()];
    let places = decode(words.as_flattened()).unwrap();
    assert_eq!(places.len(), 2);
    assert_eq!(places[0], first);
    assert_eq!(places[1], last);
    expect_word(&mut writes, 200, 16);
    expect_word(&mut writes, 184, DEST.vaddr());
    expect_word(&mut writes, inserted.offset - BASE, inserted.addend as u64);
    assert!(writes.bytes.is_empty());
    places
}

// Do not explore the library's large-array sort for a filtered vector.
// The caller must establish the bound, and the next proof checks the
// replacement against the library for all three possible lengths.
fn sort_pair<T: Ord>(records: &mut [T]) {
    assert!(records.len() <= 2);
    if records.len() == 2 && records[0] > records[1] {
        records.swap(0, 1);
    }
}

#[kani::proof]
#[kani::unwind(3)]
fn bounded_sort_agrees_with_the_library() {
    let pair: [u64; 2] = kani::any();
    let check = |len| {
        let mut expected = pair;
        expected[..len].sort_unstable();
        let mut actual = pair;
        sort_pair(&mut actual[..len]);
        assert_eq!(actual[0], expected[0]);
        assert_eq!(actual[1], expected[1]);
    };
    check(0);
    check(1);
    check(2);

    // Check the production encoder's in-place ordering against the stub
    // for every pair of even sites, including non-word-aligned addresses.
    let mut sites = [pair[0] & !1, pair[1] & !1];
    let mut expected = sites;
    sort_pair(&mut expected);
    let words = bald_elf_relr::encode(&mut sites, bald_elf_relr::WordSize::Eight);
    assert_eq!(sites[0], expected[0]);
    assert_eq!(sites[1], expected[1]);
    assert_eq!(words[0], expected[0]);
    assert_eq!(words.len(), 1 + usize::from(expected[0] != expected[1]));
    kani::cover!(pair[0] > pair[1] && expected[0] & 7 != 0 && words.len() == 2, "descending pair with unaligned base");
    kani::cover!(words.len() == 1, "duplicate sites collapse");
}

// Same addresses as the native image fixture. Supply its parsed tags
// and PT_LOAD mapping. Use the first edit's table as the second input.
#[kani::proof]
#[kani::stub(<[u64]>::sort_unstable, sort_pair)]
#[kani::stub(std::vec::Vec::new, empty)]
#[kani::stub(std::vec::Vec::push, reserved_push)]
#[kani::unwind(3)]
fn two_edits_replace_the_sites_and_addends_seen_by_the_next_image() {
    let table = Table { places: vec![A, B], tags: tags(BASE + 240) };
    let mut writes = Writes::default();
    writes.bytes = Vec::with_capacity(4);
    let c = Rela { kind: RELATIVE, offset: C, sym: 0, addend: kani::any() };
    let file = |site: u64| site.checked_sub(BASE);
    let (other, extent) = table.rewrite(DEST, file, |site| site == B, &[c], RELATIVE, &mut writes).unwrap();
    assert!(other.is_empty());
    assert_eq!(extent, DEST.with_used(16).unwrap());
    let places = pair(writes, c, A, C);

    let table = Table { places, tags: tags(extent.vaddr()) };
    let mut writes = Writes::default();
    writes.bytes = Vec::with_capacity(4);
    let b = Rela { kind: RELATIVE, offset: B, sym: 0, addend: kani::any() };
    let area = DEST.with_used(16).unwrap();
    let (other, extent) = table.rewrite(area, file, |site| site == A, &[b], RELATIVE, &mut writes).unwrap();
    assert!(other.is_empty());
    assert_eq!(extent, DEST.with_used(16).unwrap());
    pair(writes, b, B, C);
    kani::cover!(b.addend == i64::MIN && c.addend == i64::MAX, "signed limits across both edits");
}

#[kani::proof]
#[kani::stub(<[u64]>::sort_unstable, sort_pair)]
#[kani::stub(std::vec::Vec::new, empty)]
#[kani::stub(std::vec::Vec::push, reserved_push)]
#[kani::unwind(3)]
fn removing_all_sites_retains_unpacked_rela() {
    let table = Table { places: vec![A, C], tags: tags(DEST.vaddr()) };
    let mut writes = Writes::default();
    writes.bytes = Vec::with_capacity(4);
    let class: u8 = kani::any();
    kani::assume(class < 3);
    let mut record = Rela { kind: RELATIVE, offset: B, sym: 0, addend: kani::any() };
    match class {
        0 => record.offset += 1,
        1 => record.sym = 7,
        _ => record.kind = bald_elf_types::R_X86_64_64,
    }
    let file = |site: u64| site.checked_sub(BASE);
    let (other, extent) = table.rewrite(DEST, file, |_| true, &[record], RELATIVE, &mut writes).unwrap();
    assert_eq!(other.len(), 1);
    assert!(other[0] == record);
    assert_eq!(extent, DEST);
    expect_word(&mut writes, 200, 0);
    expect_word(&mut writes, 184, DEST.vaddr());
    assert!(writes.bytes.is_empty());
    kani::cover!(class == 0, "odd site");
    kani::cover!(class == 1, "symbolic relative");
    kani::cover!(class == 2, "non-relative");
}

// Fail after queuing at least one addend. The caller already has an
// unrelated write whose offset and contents must both survive.
#[kani::proof]
#[kani::stub(<[u64]>::sort_unstable, sort_pair)]
#[kani::stub(std::vec::Vec::new, empty)]
#[kani::stub(std::vec::Vec::push, reserved_push)]
#[kani::unwind(4)]
fn a_rejected_edit_restores_the_write_queue() {
    let table = Table { places: vec![A, B], tags: tags(BASE + 240) };
    let mut writes = Writes::default();
    writes.bytes = Vec::with_capacity(3);
    let prior: u64 = kani::any();
    writes.put(128, prior.to_le_bytes().to_vec());
    let b = Rela { kind: RELATIVE, offset: B, sym: 0, addend: kani::any() };
    let c = Rela { offset: C, addend: kani::any(), ..b };
    let mapped: bool = kani::any();
    let file = |site: u64| (site == B || mapped).then_some(site - BASE);
    let room = Area::new(BASE + 264, 264, 0, if mapped { 8 } else { 16 }).unwrap();
    let result = table.rewrite(room, file, |_| true, &[b, c], RELATIVE, &mut writes);
    assert!(result.is_err());
    expect_word(&mut writes, 128, prior);
    assert!(writes.bytes.is_empty());
    kani::cover!(!mapped, "the second addend has no file offset");
    kani::cover!(mapped, "both addends map but the table does not fit");
}
