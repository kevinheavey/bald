//! The rows of a Mach-O symbol table and the strings they name, written by
//! every thread. A name is stored once, where its first row in table order
//! needs it, so the table does not depend on how many threads wrote it.
use anyhow::{Context, Result};
use bald_macho_names::NameTable;
use bald_macho_symtab_events::{Event, Name};
use bald_macho_types::Nlist64;
use bald_par::Par;
use rayon::iter::{IndexedParallelIterator, ParallelIterator};
use rustc_hash::FxHashMap;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

/// Some consecutive events of the table, written by one thread.
#[derive(Default)]
pub struct Chunk<'data> {
    events: Vec<Event<'data>>,
    /// The events whose names the name table does not hold.
    texts: Vec<u32>,
}

impl<'data> Chunk<'data> {
    pub fn events(&self) -> &[Event<'data>] {
        &self.events
    }
}

/// Where each name's string goes: in the high half, the first chunk to name
/// it, inverted, so that the greatest claim wins and zero is none; in the low
/// half, one past its offset within that chunk's strings, or zero before it
/// has one. An empty name never gets one.
struct Place(AtomicU64);

impl Place {
    fn claimed(chunk: usize) -> u64 {
        u64::from(!(chunk as u32)) << 32
    }

    /// The chunk that stores the string, and its offset there.
    #[inline]
    fn get(&self) -> Option<(usize, u32)> {
        let word = self.0.load(Relaxed);
        Some((!((word >> 32) as u32) as usize, (word as u32).checked_sub(1)?))
    }
}

/// The chunk that stores each name of a name table.
pub struct Claims(Vec<AtomicU64>);

impl Claims {
    pub fn new(names: &NameTable<'_>) -> Self {
        Self(bytemuck::allocation::zeroed_vec(names.len()))
    }

    /// Make `events` the table's chunk number `chunk`. Chunks may come in any
    /// order.
    pub fn chunk<'data>(&self, chunk: usize, events: Vec<Event<'data>>) -> Chunk<'data> {
        let claimed = Place::claimed(chunk);
        let mut texts = Vec::new();
        for (index, event) in events.iter().enumerate() {
            match event {
                Event::Symbol { name: Name::Named(id), .. } | Event::Intern(Name::Named(id)) => {
                    let place = &self.0[id.index()];
                    if place.load(Relaxed) < claimed {
                        place.fetch_max(claimed, Relaxed);
                    }
                }
                // Function ends have empty names, which take no place.
                Event::Symbol { name: Name::Bytes(b""), .. } | Event::Defined(..) => {}
                Event::Symbol { .. } | Event::Intern(_) => texts.push(index as u32),
            }
        }
        Chunk { events, texts }
    }
}

/// The names of a table and where their strings go.
struct Strings<'a> {
    names: &'a NameTable<'a>,
    named: Vec<Place>,
    /// Names from outside the name table.
    texts: Vec<(Vec<u8>, Place)>,
}

impl Strings<'_> {
    /// The name's place and bytes, but for an empty one without an ID.
    #[inline]
    fn get(&self, name: &Name<'_>) -> Option<(&Place, &[u8])> {
        match name {
            Name::Named(id) => Some((&self.named[id.index()], self.names.get(*id))),
            Name::Text(text) => self.texts.get(*text as usize).map(|(bytes, place)| (place, bytes.as_slice())),
            Name::Bytes(bytes) => {
                debug_assert!(bytes.is_empty(), "a text has no number");
                None
            }
            Name::Owned(_) => unreachable!("every owned name has a number"),
        }
    }

    /// Give each name that `chunk` stores its offset there. Returns how many
    /// rows and string bytes the chunk holds.
    fn lay_out(&self, number: usize, chunk: &Chunk<'_>) -> Result<(usize, usize)> {
        let claimed = Place::claimed(number);
        let (mut rows, mut len) = (0, 0usize);
        for event in &chunk.events {
            let (Event::Symbol { name, .. } | Event::Intern(name)) = event else { continue };
            rows += usize::from(matches!(event, Event::Symbol { .. }));
            let Some((Place(place), bytes)) = self.get(name) else { continue };
            // Only the chunk that stores the name writes its place.
            if place.load(Relaxed) == claimed && !bytes.is_empty() {
                let past = u32::try_from(len + 1).context(TOO_LONG)?;
                place.store(claimed | u64::from(past), Relaxed);
                len += bytes.len() + 1;
            }
        }
        Ok((rows, len))
    }
}

const TOO_LONG: &str = "Mach-O string table exceeds 4 GiB";

/// Append a string that no earlier row shares.
pub fn append(strtab: &mut Vec<u8>, name: &[u8]) -> Result<u32> {
    let offset = u32::try_from(strtab.len()).context(TOO_LONG)?;
    u32::try_from(strtab.len() + name.len() + 1).context(TOO_LONG)?;
    strtab.extend_from_slice(name);
    strtab.push(0);
    Ok(offset)
}

/// The rows of `chunks`, which `claims` made, and their string table, with
/// room for `more` rows and string bytes. Also returns the first row of each
/// chunk.
pub fn write(
    par: &Par,
    names: &NameTable<'_>,
    Claims(claims): Claims,
    mut chunks: Vec<Chunk<'_>>,
    more: (usize, usize),
) -> Result<(Vec<Nlist64>, Vec<u8>, Vec<usize>)> {
    let texts = number_texts(&mut chunks);
    let strings = Strings { names, named: claims.into_iter().map(Place).collect(), texts };
    let sizes: Vec<(usize, usize)> =
        par.iter(&chunks).enumerate().map(|(number, chunk)| strings.lay_out(number, chunk)).collect::<Result<_>>()?;
    // The empty string is at offset zero.
    let (mut row, mut offset) = (0, 1usize);
    let mut starts = Vec::with_capacity(chunks.len());
    let mut bases = Vec::with_capacity(chunks.len());
    for &(rows, len) in &sizes {
        starts.push(row);
        bases.push(u32::try_from(offset).context(TOO_LONG)?);
        row += rows;
        offset += len;
    }
    u32::try_from(offset).context(TOO_LONG)?;
    let (mut nlists, mut strtab) = (Vec::with_capacity(row + more.0), Vec::with_capacity(offset + more.1));
    strtab.push(0);
    bald_fill_regions::append_pair(
        par,
        (&mut nlists, &mut strtab),
        sizes.iter().copied(),
        |number, mut rows, mut bytes| {
            let mut stored = 0;
            for event in &chunks[number].events {
                let (Event::Symbol { name, .. } | Event::Intern(name)) = event else { continue };
                let stored_at = strings.get(name).and_then(|(place, name)| Some((place.get()?, name)));
                let n_strx = stored_at.map_or(0, |((chunk, offset), name)| {
                    // Strings are stored in the order their offsets were given.
                    if chunk == number && offset == stored {
                        bytes.extend_from_slice(name);
                        bytes.push(0);
                        stored += name.len() as u32 + 1;
                    }
                    bases[chunk] + offset
                });
                if let &Event::Symbol { n_type, n_sect, n_desc, n_value, .. } = event {
                    rows.push(Nlist64 { n_strx, n_type, n_sect, n_desc, n_value });
                }
            }
            (rows.finish(), bytes.finish())
        },
    );
    par.into_iter(chunks).for_each(drop);
    Ok((nlists, strtab, starts))
}

/// Number the distinct names from outside the name table, which are few.
fn number_texts(chunks: &mut [Chunk<'_>]) -> Vec<(Vec<u8>, Place)> {
    let mut numbers = FxHashMap::<Vec<u8>, u32>::default();
    let mut places = Vec::new();
    for (number, chunk) in chunks.iter_mut().enumerate() {
        for &index in &chunk.texts {
            let (Event::Symbol { name, .. } | Event::Intern(name)) = &mut chunk.events[index as usize] else {
                unreachable!("a definition has no row")
            };
            let text = match std::mem::replace(name, Name::Text(0)) {
                Name::Bytes(bytes) => bytes.to_vec(),
                Name::Owned(text) => text,
                Name::Named(_) | Name::Text(_) => unreachable!("not a text"),
            };
            *name = Name::Text(*numbers.entry(text).or_insert_with(|| {
                places.push(Place(AtomicU64::new(Place::claimed(number))));
                places.len() as u32 - 1
            }));
        }
    }
    let mut texts: Vec<_> = numbers.into_iter().collect();
    texts.sort_unstable_by_key(|&(_, number)| number);
    texts.into_iter().map(|(text, _)| text).zip(places).collect()
}
