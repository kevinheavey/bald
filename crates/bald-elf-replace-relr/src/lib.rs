//! The packed relative relocations of a re-placed image (`.relr.dyn`,
//! `-z pack-relative-relocs`).
//!
//! The table says where the loader adds the load address, a bit for each
//! word after an address: nothing in it can be changed where it is. A
//! patch reads it whole, drops the places the changed objects had, adds
//! theirs now, and writes it again; a large program's is a few hundred
//! kilobytes. The value the loader adds to is in the word itself, which a
//! patch writes there. A relocation at an odd address cannot be packed
//! and stays in `.rela.dyn`, as a full link leaves it.

#![cfg_attr(kani, feature(allocator_api, vec_push_within_capacity))]
#![cfg_attr(all(kani, test), feature(stmt_expr_attributes, proc_macro_hygiene))]

use bald_elf_replace_elf::{Rela, Writes, span};

/// A table's extent for its section header: address, offset and size.
pub type Extent = (u64, u64, u64);
use bald_elf_replace_image::{Dynamic, Image};
use bald_elf_replace_spans::cursor::Area;
use bald_elf_replace_state::State;
use bald_elf_types::{DT_RELR, DT_RELRSZ};

/// Sites named by one word. A direct address has just slot zero.
/// The exclusive end of the entire window fits in an ELF64 address.
struct Bitmap {
    base: u64,
    bits: u64,
}

impl Bitmap {
    fn take(cursor: &mut u64, entry: u64) -> Option<Self> {
        let base = *cursor;
        *cursor = base.checked_add(63 * 8)?;
        Some(Self { base, bits: entry >> 1 })
    }
}

impl Iterator for Bitmap {
    type Item = u64;

    fn next(&mut self) -> Option<u64> {
        if self.bits == 0 {
            return None;
        }
        let slot = self.bits.trailing_zeros();
        self.bits &= self.bits - 1;
        Some(self.base + 8 * u64::from(slot))
    }
}

/// Exclusive end of the last decoded window. None before the first
/// direct address. A later direct address always starts its own window.
#[derive(Default)]
struct Cursor(Option<u64>);

impl Cursor {
    fn read(&mut self, bytes: [u8; 8]) -> Option<Bitmap> {
        let word = u64::from_le_bytes(bytes);
        if word & 1 != 0 {
            return Bitmap::take(self.0.as_mut()?, word);
        }
        self.0 = Some(word.checked_add(8)?);
        Some(Bitmap { base: word, bits: 1 })
    }
}

/// The places a table of 64-bit entries names, in its order.
pub(crate) fn decode(table: &[u8]) -> Option<Vec<u64>> {
    let (words, rest) = table.as_chunks::<8>();
    rest.is_empty().then_some(())?;
    let Some((&first, remaining)) = words.split_first() else { return Some(Vec::new()) };
    let mut cursor = Cursor::default();
    // The first accepted word is necessarily a direct singleton. Check
    // it before reserving space proportional to the entire table.
    let first = cursor.read(first)?.base;
    let mut places = Vec::with_capacity(words.len() * 8);
    places.push(first);
    for &word in remaining {
        for place in cursor.read(word)? {
            places.push(place);
        }
    }
    Some(places)
}

/// Keep the two destinations from the original lookup. Publication
/// cannot discover a missing tag after queuing the first update.
struct Tags {
    address: u64,
    size: u64,
}

impl Tags {
    fn read(dynamic: &Dynamic) -> Option<(Self, u64, u64)> {
        let (address_at, address) = dynamic.get(DT_RELR as u64)?;
        let (size_at, size) = dynamic.get(DT_RELRSZ as u64)?;
        Some((Self { address: address_at, size: size_at }, address, size))
    }
}

struct Table {
    places: Vec<u64>,
    tags: Tags,
}

fn table(image: &Image<'_>) -> Result<Option<Table>, String> {
    let Some((tags, address, size)) = image.dynamic.as_ref().and_then(Tags::read) else {
        return Ok(None);
    };
    let bytes = image.elf.offset_of(address).and_then(|offset| span(image.elf.data, offset, size));
    let places = bytes.and_then(decode).ok_or("the packed relocations are malformed")?;
    Ok(Some(Table { places, tags }))
}

/// The image's packed relocations as records: each place, and the value
/// the image has there for the loader to add to.
pub fn relatives(image: &Image<'_>, kind: u32) -> Vec<Rela> {
    let places = table(image).ok().flatten().map(|table| table.places).unwrap_or_default();
    let value = |place: u64| {
        let word = image.elf.offset_of(place).and_then(|offset| span(image.elf.data, offset, 8))?;
        Some(i64::from_le_bytes(word.try_into().ok()?))
    };
    places.into_iter().filter_map(|place| Some(Rela { offset: place, sym: 0, kind, addend: value(place)? })).collect()
}

/// Where the file has the byte loaded at `address`: in the image, or in a
/// segment the patch that is being made adds.
fn offset(image: &Image<'_>, state: &State, address: u64) -> Option<u64> {
    let added = |area: &Area| {
        address
            .checked_sub(area.vaddr())
            .filter(|&within| within < area.capacity())
            .map(|within| area.offset() + within)
    };
    image.elf.offset_of(address).or_else(|| [state.code, state.rodata, state.data].iter().find_map(added))
}

fn packable(record: &Rela, relative: u32) -> bool {
    record.kind == relative && record.sym == 0 && record.offset & 1 == 0
}

// A link that packs omits the table until it has a use for it. A patch
// cannot create the table when the first packable relocation arrives.
fn without_table(asked: bool, new: &[Rela], relative: u32) -> Option<&[Rela]> {
    let needs_table = asked && new.iter().any(|record| packable(record, relative));
    (!needs_table).then_some(new)
}

fn retained(place: u64, gone: &impl Fn(u64) -> bool) -> Option<u64> {
    (!gone(place)).then_some(place)
}

// The packed route carries both the original record and its mapped
// addend destination. An unmapped packed site rejects the whole edit.
enum Route<'a> {
    Packed { at: u64, record: &'a Rela },
    Unpacked(&'a Rela),
}

fn route<'a>(record: &'a Rela, relative: u32, file_offset: &impl Fn(u64) -> Option<u64>) -> Option<Route<'a>> {
    if packable(record, relative) {
        Some(Route::Packed { at: file_offset(record.offset)?, record })
    } else {
        Some(Route::Unpacked(record))
    }
}

/// The table without the places `gone` holds of and with those of the
/// relative ones of `new` that can be packed, written where `state` has
/// it; each new place's word holds its value. Returns the records of
/// `new` that stay in `.rela.dyn`, and the table's extent (address,
/// offset, size) for its section header; all of `new` and no extent where
/// the image has no such table and its link did not ask for one (`asked`,
/// `-z pack-relative-relocs`).
pub fn rewrite(
    image: &Image<'_>,
    state: &mut State,
    gone: &(impl Fn(u64) -> bool + ?Sized),
    new: &[Rela],
    relative: u32,
    asked: bool,
    writes: &mut Writes,
) -> Result<(Vec<Rela>, Option<Extent>), String> {
    let Some(table) = table(image)? else {
        let records = without_table(asked, new, relative)
            .ok_or("a relative relocation needs the packed table the full link had no use for")?;
        return Ok((records.to_vec(), None));
    };
    let (other, area) = table.rewrite(state.relr, |site| offset(image, state, site), gone, new, relative, writes)?;
    state.relr = area;
    Ok((other, Some((area.vaddr(), area.offset(), area.used()))))
}

mod edit;

#[cfg(kani)]
mod induction;
#[cfg(kani)]
mod proofs;

#[cfg(test)]
mod tests {
    use super::decode;
    #[test]
    fn the_last_padding_window_must_fit_even_if_it_names_nothing() {
        // At this base the final window's exclusive end is 2^64. Dropping
        // the padding saves the single-site case, but a real bitmap still
        // needs that room even if its highest named place fits.
        let base = u64::MAX - 511;
        for start in [base - 2, base] {
            let encode = |other| {
                let words = bald_elf_relr::encode(&mut [other, start], bald_elf_relr::WordSize::Eight);
                words.into_iter().flat_map(u64::to_le_bytes).collect::<Vec<_>>()
            };
            let mut padded = encode(start);
            assert_eq!(super::decode(&padded), Some(vec![start]));
            padded.extend(1u64.to_le_bytes());
            assert_eq!(super::decode(&padded), (start < base).then_some(vec![start]));
            let last = start + 63 * 8;
            assert_eq!(super::decode(&encode(last)), (start < base).then_some(vec![start, last]));
        }
    }

    #[test]
    fn a_table_decodes_to_the_places_it_was_made_of() {
        let mut places: Vec<u64> = vec![0x1000, 0x1008, 0x1018, 0x1200, 0x1208, 0x3000, 0x3002, 0x9ff8];
        places.extend((0..200).map(|n| 0x2_0000 + 16 * n));
        places.sort_unstable();
        let words = bald_elf_relr::encode(&mut places.clone(), bald_elf_relr::WordSize::Eight);
        let bytes: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
        assert_eq!(decode(&bytes), Some(places));
        // A bitmap with no address before it, and a ragged table.
        assert_eq!(decode(&3u64.to_le_bytes()), None);
        assert_eq!(decode(&[0; 7]), None);
    }

    #[test]
    fn repeated_direct_resets_and_empty_windows_keep_table_order() {
        let mut bytes = Vec::new();
        let mut expected = Vec::new();
        for i in 0..2048u64 {
            // Include unaligned, repeated and backward addresses. Each
            // direct resets the cursor regardless of the preceding bitmap.
            let address = (i % 31) * 34;
            let bitmap = match i % 4 {
                0 => u64::MAX,
                1 => 1,
                2 => (1 << 63) | 1,
                _ => i.rotate_right(3) | 1,
            };
            for word in [address, 1, bitmap] {
                bytes.extend_from_slice(&word.to_le_bytes());
            }
            expected.push(address);
            for bit in 1..64 {
                if bitmap & (1 << bit) != 0 {
                    expected.push(address + 8 * (63 + bit));
                }
            }
        }
        assert_eq!(decode(&bytes), Some(expected));
        assert!(decode(&bytes[..bytes.len() - 1]).is_none());
        bytes.extend_from_slice(&(u64::MAX - 9).to_le_bytes());
        assert!(decode(&bytes).is_some());
        bytes.extend_from_slice(&1u64.to_le_bytes());
        assert!(decode(&bytes).is_none());
    }

    #[test]
    fn a_bitmap_requires_room_for_the_whole_window() {
        let high_bit = (1u64 << 63) | 1;
        let table = |start: u64, entry: u64| [start.to_le_bytes(), entry.to_le_bytes()].concat();
        let last_base = u64::MAX - 513; // Largest even direct entry with room for its following bitmap.
        assert_eq!(decode(&table(last_base, high_bit)), Some(vec![last_base, last_base + 63 * 8]));
        assert_eq!(decode(&table(last_base + 2, 1)), None); // Even an empty bitmap advances 63 words.
        assert_eq!(decode(&table(u64::MAX - 15, 5)), None);
    }
}

#[cfg(all(kani, test))]
mod transactions;

/// Single operations for the cross-crate RELR history proof.
#[cfg(kani)]
pub mod observation {
    use super::{Cursor, Rela, retained, route};

    pub fn read(before: Option<u64>, bytes: [u8; 8], query: u64) -> Option<(u64, u64, u64, bool)> {
        let mut cursor = Cursor(before);
        let mut window = cursor.read(bytes)?;
        let bits = window.bits;
        // X72 partitions a bitmap at any consumed prefix. Skip lower
        // slots and ask the real iterator for the next remaining site.
        let first = query.saturating_sub(window.base) / 8;
        window.bits &= u64::MAX << first.min(63);
        let found = window.next() == Some(query);
        Some((window.base, bits, cursor.0.unwrap(), found))
    }

    pub fn keep(site: u64, removed: bool) -> bool {
        retained(site, &|place| {
            assert!(place == site);
            removed
        })
        .is_some()
    }

    pub fn add(record: &Rela, kind: u32, offset: Option<u64>) -> Result<Option<(u64, [u8; 8])>, ()> {
        let routed = route(record, kind, &|site| {
            assert!(site == record.offset);
            offset
        })
        .ok_or(())?;
        Ok(super::edit::appended(routed, record, offset.unwrap_or(0)))
    }
}

#[cfg(all(kani, test))]
mod published {
    include!("../tests/kani/relr_loaded.rs");
}
