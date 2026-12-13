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

use bald_elf_replace_elf::{Rela, Writes, span};

/// A table's extent for its section header: address, offset and size.
pub type Extent = (u64, u64, u64);
use bald_elf_replace_image::{Dynamic, Image};
use bald_elf_replace_spans::cursor::Area;
use bald_elf_replace_state::State;
use bald_elf_types::{DT_RELR, DT_RELRSZ};

/// Set bits in a 63-word window whose exclusive end fits in an ELF64 address.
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

/// The places a table of 64-bit entries names, in its order.
pub(crate) fn decode(table: &[u8]) -> Option<Vec<u64>> {
    let (words, rest) = table.as_chunks::<8>();
    rest.is_empty().then_some(())?;
    let Some((first, remaining)) = words.split_first() else { return Some(Vec::new()) };
    let first = u64::from_le_bytes(*first);
    if first & 1 != 0 {
        return None;
    }
    let mut next = first.checked_add(8)?;
    let mut places = Vec::with_capacity(words.len() * 8);
    places.push(first);
    for word in remaining.iter().map(|word| u64::from_le_bytes(*word)) {
        if word & 1 == 0 {
            next = word.checked_add(8)?;
            places.push(word);
            continue;
        }
        for place in Bitmap::take(&mut next, word)? {
            places.push(place);
        }
    }
    Some(places)
}

/// A decoded table paired with the dynamic entries to update when it moves.
struct Table<'a> {
    places: Vec<u64>,
    dynamic: &'a Dynamic,
}

fn table<'a>(image: &'a Image<'_>) -> Result<Option<Table<'a>>, String> {
    let Some(dynamic) = image.dynamic.as_ref() else {
        return Ok(None);
    };
    let (Some((_, address)), Some((_, size))) = (dynamic.get(DT_RELR as u64), dynamic.get(DT_RELRSZ as u64)) else {
        return Ok(None);
    };
    let bytes = image.elf.offset_of(address).and_then(|offset| span(image.elf.data, offset, size));
    let places = bytes.and_then(decode).ok_or("the packed relocations are malformed")?;
    Ok(Some(Table { places, dynamic }))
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
    gone: &dyn Fn(u64) -> bool,
    new: &[Rela],
    relative: u32,
    asked: bool,
    writes: &mut Writes,
) -> Result<(Vec<Rela>, Option<Extent>), String> {
    let Some(table) = table(image)? else {
        // A link that packs leaves the table out while it has nothing to put
        // there: with a relative relocation now, a full link makes one.
        let packs = |record: &Rela| record.kind == relative && record.sym == 0 && record.offset & 1 == 0;
        if asked && new.iter().any(packs) {
            return Err("a relative relocation needs the packed table the full link had no use for".into());
        }
        return Ok((new.to_vec(), None));
    };
    let (other, area) = table.rewrite(state.relr, |site| offset(image, state, site), gone, new, relative, writes)?;
    state.relr = area;
    Ok((other, Some((area.vaddr(), area.offset(), area.used()))))
}

impl Table<'_> {
    fn rewrite(
        self,
        area: Area,
        file_offset: impl Fn(u64) -> Option<u64>,
        gone: impl Fn(u64) -> bool,
        new: &[Rela],
        relative: u32,
        writes: &mut Writes,
    ) -> Result<(Vec<Rela>, Area), String> {
        let packs = |record: &&Rela| record.kind == relative && record.sym == 0 && record.offset & 1 == 0;
        let mut places: Vec<u64> = self.places.into_iter().filter(|&place| !gone(place)).collect();
        for record in new.iter().filter(packs) {
            let at = file_offset(record.offset).ok_or("a packed relocation is outside the file")?;
            writes.put(at, record.addend.to_le_bytes().to_vec());
            places.push(record.offset);
        }
        places.sort_unstable();
        places.dedup();
        let words = bald_elf_relr::encode(&mut places, bald_elf_relr::WordSize::Eight);
        let mut bytes = Vec::with_capacity(words.len() * 8);
        for word in words {
            bytes.extend_from_slice(&word.to_le_bytes());
        }
        let size = bytes.len() as u64;
        let area = area.with_used(size).ok_or("the packed relocations' room is full")?;
        for (tag, value) in [(DT_RELR, area.vaddr()), (DT_RELRSZ, size)] {
            let (at, _) = self.dynamic.get(tag as u64).ok_or("a dynamic entry is missing")?;
            writes.put(at + 8, value.to_le_bytes().to_vec());
        }
        writes.put(area.offset(), bytes);
        Ok((new.iter().filter(|record| !packs(record)).copied().collect(), area))
    }
}

#[cfg(kani)]
mod proofs;

#[cfg(test)]
mod tests {
    use super::decode;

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
    fn a_bitmap_requires_room_for_the_whole_window() {
        let high_bit = (1u64 << 63) | 1;
        let table = |start: u64, entry: u64| [start.to_le_bytes(), entry.to_le_bytes()].concat();
        let last_base = u64::MAX - 513; // Largest even direct entry with room for its following bitmap.
        assert_eq!(decode(&table(last_base, high_bit)), Some(vec![last_base, last_base + 63 * 8]));
        assert_eq!(decode(&table(last_base + 2, 1)), None); // Even an empty bitmap advances 63 words.
        assert_eq!(decode(&table(u64::MAX - 15, 5)), None);
    }
}

#[cfg(test)]
mod history;
