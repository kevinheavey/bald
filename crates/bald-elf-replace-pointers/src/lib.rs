//! What points to the functions a patch moves.
//!
//! A function that outgrows its place leaves a jump there, which serves
//! every call the patch does not change. A pointer to it would serve too,
//! unless the program reads what it points to: one that copies or hashes
//! its own code would find the jump. So every pointer to a function is to
//! its body, and changes with each move: what a call does not hold of the
//! function's address, the objects the patch leaves alone have written
//! over where they are.
//!
//! The cache keeps the relocations of what the full link placed, and an
//! object an earlier patch placed is read. Each field must hold what the
//! last link wrote there. Where one does not, or is of a kind not known
//! here, the function's names are refused: its users are laid out again,
//! or the link runs in full. Pointers to one function are all changed, or
//! none is.
mod aarch64;
mod riscv;
mod x86;

use bald_elf_replace::Changed;
use bald_elf_replace_arch::Machine;
use bald_elf_replace_elf::{Rela, u64_at};
use bald_elf_replace_filter::{NameFilter, Wanted};
use bald_elf_replace_image::Image;
use bald_elf_replace_inputs::{Moved, MovedFunction, Namer, Shelf};
use bald_elf_replace_object::Object;
use bald_elf_replace_old::stable;
use bald_elf_replace_plan::Plan;
use bald_elf_replace_records::Records;
use bald_elf_replace_refused::{Movement, Refused};
use bald_elf_replace_reloc::Pointers;
use bald_elf_replace_spans::Spans;
use bald_elf_types::{PT_LOAD, SHF_ALLOC, SHF_EXECINSTR, SHT_NOBITS, SHT_RELA, STB_LOCAL};
use bald_failure::Done;
use bald_failure::Failure::{self, DoesNotFit, Malformed, Unproven};
use bald_input_cache_format::EntryView;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

/// A name of a function whose pointers change.
struct Move<'n> {
    name: &'n [u8],
    /// The function's jump, or where it is without one.
    entry: u64,
    was: u64,
    now: u64,
}

/// Why what points to a function was not found or not changed.
#[derive(Debug)]
enum Miss {
    /// The cache does not say: the object does.
    Unrecorded,
    /// A reference to the function of this move is not one known here.
    Unproven(usize),
    /// Neither says of any.
    Unreadable,
}

/// A word that points to a function, or beyond its start: its address,
/// what it holds and is to hold, and of which move.
type Word = (u64, u64, u64, usize);

/// Where the link put a section: its place in the file and its size there,
/// and the ranges of the input's it deleted.
type Place = (u64, u64, Vec<(u32, u32)>);

/// The fields that point to the functions that move.
#[derive(Default)]
struct Found {
    words: Vec<Word>,
    /// Code and distances: places in the file.
    fields: Vec<(u64, Vec<u8>)>,
    namers: Vec<Namer>,
}

/// One placed section of an object the patch leaves alone.
struct Placed<'a> {
    address: u64,
    /// Where the file has it, and what it has.
    offset: u64,
    bytes: &'a [u8],
    executable: bool,
    /// The ranges of the input's section the link deleted.
    deleted: &'a [(u32, u32)],
}

impl Placed<'_> {
    /// Where the input's byte at `offset` is in the placed section.
    fn at(&self, offset: u64) -> Option<usize> {
        let mut gone = 0;
        for &(start, length) in self.deleted {
            let (start, length) = (u64::from(start), u64::from(length));
            if offset < start {
                break;
            }
            if offset - start < length {
                return None;
            }
            gone += length;
        }
        usize::try_from(offset - gone).ok()
    }
    fn word<const N: usize>(&self, at: usize) -> Result<[u8; N], Failure> {
        self.bytes.get(at..).and_then(<[u8]>::first_chunk).copied().ok_or(Malformed)
    }
    fn instruction(&self, at: usize) -> Result<u32, Failure> {
        self.word(at).map(u32::from_le_bytes)
    }
    fn address_of(&self, at: usize) -> u64 {
        self.address.wrapping_add(at as u64)
    }
    fn put(&self, found: &mut Found, at: usize, bytes: &[u8]) {
        found.fields.push((self.offset + at as u64, bytes.to_vec()));
    }
}

/// A section's relocations, of which each machine's code is asked for the
/// `n`th's fields to change.
struct Section<'a> {
    placed: &'a Placed<'a>,
    rows: &'a dyn Fn(usize) -> Rela,
    count: usize,
    pie: bool,
    /// The local symbols that are labels in this section, if known.
    label: Option<&'a dyn Fn(u32) -> Option<u64>>,
}

impl Section<'_> {
    /// The relocation next to `n`, before or after, at `offset`, if it is
    /// of the symbol and addend of `n`'s and `kinds`.
    fn beside(&self, n: usize, offset: u64, kinds: &[u32]) -> bool {
        let this = (self.rows)(n);
        let near = [n.checked_sub(1), n.checked_add(1)].into_iter().flatten().filter(|&n| n < self.count);
        near.map(self.rows).any(|rela| {
            rela.offset == offset && rela.sym == this.sym && rela.addend == this.addend && kinds.contains(&rela.kind)
        })
    }
}

/// An error unless the field holds what the last link wrote.
fn require(holds: bool) -> Done {
    if holds { Ok(()) } else { Err(Unproven) }
}

impl Move<'_> {
    fn values(&self, addend: i64) -> (u64, u64) {
        (self.was.wrapping_add_signed(addend), self.now.wrapping_add_signed(addend))
    }
}

/// A 32-bit field that holds the distance to a function from itself.
fn distance(placed: &Placed<'_>, at: usize, (was, now): (u64, u64), found: &mut Found) -> Done {
    let place = placed.address_of(at);
    let held = i64::from(i32::from_le_bytes(placed.word(at)?));
    require(place.wrapping_add_signed(held) == was)?;
    let next = i32::try_from(now.wrapping_sub(place).cast_signed()).map_err(|_| DoesNotFit)?;
    placed.put(found, at, &next.to_le_bytes());
    Ok(())
}

struct Search<'s, 'i, 'n> {
    image: &'s Image<'i>,
    machine: Machine,
    moves: &'s [Move<'n>],
    named: Wanted<usize>,
    names: FxHashMap<&'n [u8], usize>,
    /// What refuses most names before `names` is asked.
    likely: NameFilter,
    /// The memory the patch lays out: nothing left alone is there.
    replaced: Spans,
    /// The image's loaded sections in order, and whether each is code.
    sections: Vec<(u64, u64, bool)>,
    /// The arrays of initializers this patch lays out again, and the memory
    /// of those an earlier one did: the cache has the full link's places.
    relaid: (&'s [bald_elf_replace_arrays::Relaid], Vec<(u64, u64)>),
}

impl Search<'_, '_, '_> {
    /// The loaded section `at` in the file, `size` long, and its bytes.
    fn placed<'a>(&'a self, offset: u64, size: u64, deleted: &'a [(u32, u32)]) -> Option<Placed<'a>> {
        let holds = |s: &&bald_elf_replace_elf::Segment| {
            s.kind == PT_LOAD && s.offset <= offset && offset - s.offset < s.filesz
        };
        let segment = self.image.elf.segments.iter().find(holds)?;
        let address = segment.vaddr + (offset - segment.offset);
        let relaid = self.relaid.1.iter().any(|&(start, size)| start <= address && address - start < size);
        if relaid || bald_elf_replace_arrays::holds(self.relaid.0, address) {
            return None;
        }
        // (The segments a patch added have no sections.)
        let after = self.sections.partition_point(|&(start, ..)| start <= address);
        let section = self.sections[..after].last().filter(|&&(start, size, _)| address - start < size);
        let code = segment.flags & bald_elf_types::PF_X != 0 && section.is_none_or(|&(.., code)| code);
        Some(Placed {
            address,
            offset,
            bytes: bald_elf_replace_elf::span(self.image.elf.data, offset, size)?,
            executable: code,
            deleted,
        })
    }

    /// The fields of one section, whose relocations' symbols `moved` tells.
    fn section(
        &self,
        section: &Section<'_>,
        moved: &dyn Fn(u32) -> Option<usize>,
        found: &mut Found,
    ) -> Result<(), Miss> {
        let mut slots = aarch64::Slots::default();
        for n in 0..section.count {
            let rela = (section.rows)(n);
            let Some(index) = moved(rela.sym) else { continue };
            let unproven = Miss::Unproven(index);
            let Some(at) = section.placed.at(rela.offset) else { return Err(unproven) };
            let to = &self.moves[index];
            // (A call reads its slot, where it has one.)
            let calls = self.machine.only_calls(rela.kind, section.placed.executable, section.placed.bytes, at as u64);
            let known = match self.machine {
                Machine::X86_64 => x86::field(section, (rela, at, calls), (to, index), found),
                _ if calls => Ok(()),
                Machine::Aarch64 => aarch64::field(section, n, (rela, at), (to, index), &mut slots, found),
                Machine::Riscv64 => {
                    if section.label.is_none() && riscv::paired(rela.kind) {
                        return Err(Miss::Unrecorded);
                    }
                    riscv::field(section, (rela, at), (to, index), found)
                }
            };
            known.map_err(|_| unproven)?;
        }
        slots.settle(self.moves, found).map_err(Miss::Unproven)
    }

    /// The fields of the object `entry` records, as the full link placed it.
    fn recorded(&self, entry: &EntryView<'_>, wanted: &[(u32, usize)], found: &mut Found) -> Result<(), Miss> {
        let records = Records::read(entry.patch()).ok_or(Miss::Unreadable)?;
        if records.apart() {
            return Err(Miss::Unrecorded);
        }
        let wanted: FxHashMap<u32, usize> = wanted.iter().copied().collect();
        let moved = |symbol: u32| {
            let global = symbol.checked_sub(entry.first_global)?;
            wanted.get(&global).copied()
        };
        for (section, offset, size) in records.jobs() {
            let rows = records.relocations(section).ok_or(Miss::Unreadable)?;
            if rows.is_empty() {
                // (Of debug information, which is not loaded, none is kept.)
                if records.relocated(section) && self.placed(offset, size, &[]).is_some() {
                    return Err(Miss::Unrecorded);
                }
                continue;
            }
            let symbol = |row: &[u8; 24]| u32::from_le_bytes([row[12], row[13], row[14], row[15]]);
            if !rows.iter().any(|row| moved(symbol(row)).is_some()) {
                continue;
            }
            let deleted = records.deleted(section);
            let placed = self.placed(offset, size, &deleted).ok_or(Miss::Unreadable)?;
            if self.replaced.contains(placed.address) {
                continue;
            }
            let row = |n: usize| Rela::read(&rows[n], 0).unwrap_or_default();
            let section = Section { placed: &placed, rows: &row, count: rows.len(), pie: self.image.pie, label: None };
            self.section(&section, &moved, found)?;
        }
        Ok(())
    }

    /// The fields of `object`, whose loaded sections `place` tells: where
    /// each is in the file, its size there, and what the link deleted of
    /// it; an error where that is not known.
    fn object(
        &self,
        par: &bald_par::Par,
        object: &Object<'_>,
        place: &dyn Fn(usize) -> Result<Option<Place>, Miss>,
        found: &mut Found,
    ) -> Result<(), Miss> {
        let strings = object.symbol_names();
        let symbols: Vec<Option<usize>> = (object.symbols.iter().enumerate())
            .map(|(i, symbol)| {
                let likely = symbol.binding() != STB_LOCAL && self.likely.may_hold(strings, symbol.name);
                likely.then(|| self.names.get(object.symbol_name(i)).copied()).flatten()
            })
            .collect();
        let moved = |symbol: u32| symbols.get(symbol as usize).copied().flatten();
        for (i, section) in object.elf.sections.iter().enumerate() {
            // Unwind records call, by the entry.
            if section.flags & SHF_ALLOC == 0 || object.section_name(i).starts_with(b".eh_frame") {
                continue;
            }
            let rows = object.relocations_of(par, i);
            if !rows.iter().any(|rela| moved(rela.sym).is_some()) {
                continue;
            }
            let Some((offset, size, deleted)) = place(i)? else { continue };
            let placed = self.placed(offset, size, &deleted).ok_or(Miss::Unreadable)?;
            let label = |symbol: u32| {
                let symbol = object.symbols.get(symbol as usize)?;
                (symbol.shndx as usize == i).then_some(symbol.value)
            };
            let row = |n: usize| rows[n];
            let section =
                Section { placed: &placed, rows: &row, count: rows.len(), pie: self.image.pie, label: Some(&label) };
            self.section(&section, &moved, found)?;
        }
        Ok(())
    }

    /// Every field of what the patch leaves alone.
    fn everywhere(
        &self,
        par: &bald_par::Par,
        shelf: &Shelf<'_, '_, '_>,
        changed: &[Changed<'_>],
    ) -> Result<Found, Miss> {
        let mut found = Found::default();
        let image = self.image;
        // What the patch only adds to stays as it is.
        for c in changed {
            let Some(present) = &c.old.present else { continue };
            let place = |section: usize| {
                let Some(&address) = present.get(&section) else { return Ok(None) };
                if c.old.shrunk.contains(&section) {
                    return Err(Miss::Unreadable);
                }
                let offset = image.elf.offset_of(address).ok_or(Miss::Unreadable)?;
                Ok(Some((offset, c.object.elf.sections[section].size, Vec::new())))
            };
            self.object(par, &c.object, &place, &mut found)?;
        }
        let keys: FxHashSet<&str> = changed.iter().map(|c| c.key.as_str()).collect();
        let state: FxHashMap<&str, _> =
            shelf.state.iter().flat_map(|state| &state.objects).map(|object| (object.key.as_str(), object)).collect();
        let gone: FxHashSet<&str> =
            shelf.others.changes.churn.iter().flat_map(|churn| churn.removed.iter().map(String::as_str)).collect();
        let entries: Vec<_> = shelf.loaded.index.iter().collect();
        type Said<'e, 'l> = Option<(String, &'e EntryView<'l>, Result<Found, Miss>)>;
        let (namers, said): (Vec<_>, Vec<Said<'_, '_>>) = (par.into_iter(entries))
            .filter_map(|(&key, entry)| {
                let wanted: Vec<(u32, usize)> = (entry.meta().iter().zip(0..))
                    .filter_map(|(meta, at)| Some((at, *self.named.get(meta)?)))
                    .collect();
                // A record of some of its names may leave out one that moves.
                let whole = entry.nsyms.saturating_sub(entry.first_global) as usize == entry.meta().len();
                if wanted.is_empty() && whole {
                    return None;
                }
                // (Bit 20 of a record: the object defines the name.)
                let own = |&(at, index): &(u32, usize)| (index, entry.meta()[at as usize].flags & 1 << 20 != 0);
                let namer = Namer { key: key.to_vec(), functions: wanted.iter().map(own).collect() };
                let key = std::str::from_utf8(key).ok()?;
                let stable = stable(key);
                if keys.contains(stable.as_str()) || state.contains_key(stable.as_str()) || gone.contains(key) {
                    return Some((namer, None));
                }
                let mut found = Found::default();
                let said = if whole { self.recorded(entry, &wanted, &mut found) } else { Err(Miss::Unreadable) };
                let said = match said.map(|()| found) {
                    Ok(found) if found.words.is_empty() && found.fields.is_empty() => None,
                    said => Some((stable, entry, said)),
                };
                Some((namer, said))
            })
            .unzip();
        found.namers = namers;
        let mut read: FxHashMap<String, Option<&EntryView<'_>>> = FxHashMap::default();
        for (key, entry, said) in said.into_iter().flatten() {
            match said {
                Ok(mut more) => {
                    found.words.append(&mut more.words);
                    found.fields.append(&mut more.fields);
                }
                Err(Miss::Unrecorded) => {
                    if read.insert(key, Some(entry)).is_some() {
                        return Err(Miss::Unreadable);
                    }
                }
                Err(miss) => {
                    // (The cache keeps the records of codegen units a relink dropped.)
                    let noted = |paths: &FxHashSet<&str>| paths.iter().any(|path| *stable(path) == key);
                    if key.ends_with(')') || shelf.others.noted().is_none_or(noted) {
                        return Err(miss);
                    }
                }
            }
        }
        for (key, object) in state {
            let uses = object.undefined.iter().chain(object.names.iter().map(|name| &name.name)).chain(&object.spare);
            if !keys.contains(key) && uses.into_iter().any(|name| self.names.contains_key(name.as_slice())) {
                read.insert(key.to_owned(), None);
            }
        }
        if read.is_empty() {
            return Ok(found);
        }
        let mut objects = shelf.keyed(par, &read.keys().cloned().collect());
        objects.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        if objects.len() != read.len() || objects.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(Miss::Unreadable);
        }
        for (key, data) in objects {
            match read.get(&key).copied().flatten() {
                Some(entry) => {
                    // As the cache's offsets have it: with the padding a link trims.
                    let object = Object::parse(par, data).map_err(|_| Miss::Unreadable)?;
                    let records = Records::read(entry.patch()).ok_or(Miss::Unreadable)?;
                    let jobs: FxHashMap<usize, (u64, u64)> =
                        records.jobs().map(|(section, at, size)| (section, (at, size))).collect();
                    let place = |section: usize| {
                        let job = jobs.get(&section);
                        Ok(job.map(|&(offset, size)| (offset, size, records.deleted(section))))
                    };
                    self.object(par, &object, &place, &mut found)?;
                }
                None => {
                    let object = Object::parse_in(par, data, &shelf.copies).map_err(|_| Miss::Unreadable)?;
                    let record = shelf.state.iter().flat_map(|state| &state.objects).find(|o| o.key == key);
                    let record = record.ok_or(Miss::Unreadable)?;
                    let placed: FxHashMap<usize, u64> =
                        record.placed.iter().map(|&(index, at)| (index as usize, at)).collect();
                    let mut ranges = bald_elf_replace_spans::Taken::default();
                    record
                        .ranges
                        .iter()
                        .filter(|range| range.1 != 0)
                        .for_each(|&(start, size, _)| ranges.push((start, size)));
                    let place = |section: usize| {
                        let Some(&address) = placed.get(&section) else { return Ok(None) };
                        let offset = image.elf.offset_of(address).ok_or(Miss::Unreadable)?;
                        // One it does not have, another object's copy being the image's, is not where this says. One that
                        // others were folded into is there, though its record leaves it to them.
                        let folded = |folds: &bald_elf_replace_folds::Folds| {
                            folds.holds(offset, object.elf.sections[section].size)
                        };
                        if !ranges.meets(address, 1) && !image.folds.as_deref().is_some_and(folded) {
                            return Ok(None);
                        }
                        Ok(Some((offset, object.elf.sections[section].size, Vec::new())))
                    };
                    self.object(par, &object, &place, &mut found)?;
                }
            }
        }
        Ok(found)
    }

    /// Write each word where the file holds it, and tell those the loader
    /// relocates, whose records hold them too.
    fn settle(&self, par: &bald_par::Par, found: Found, pointers: &mut Pointers) -> Result<(), Miss> {
        let image = self.image;
        pointers.fields = found.fields;
        let mut words: FxHashMap<u64, (u64, u64, usize)> = FxHashMap::default();
        for (at, was, now, index) in found.words {
            if words.insert(at, (was, now, index)).is_some_and(|other| (other.0, other.1) != (was, now)) {
                return Err(Miss::Unproven(index));
            }
        }
        if words.is_empty() {
            return Ok(());
        }
        let held = |at: u64| {
            let offset = image.elf.offset_of(at)?;
            Some((offset, u64_at(image.elf.data, usize::try_from(offset).ok()?)?))
        };
        if !image.pie {
            for (at, (was, now, index)) in words {
                let (offset, _) = held(at).filter(|&(_, held)| held == was).ok_or(Miss::Unproven(index))?;
                pointers.fields.push((offset, now.to_le_bytes().to_vec()));
            }
            return Ok(());
        }
        let kinds = self.machine.kinds();
        let mut told: Vec<Rela> = Vec::new();
        let loaded = |s: &&bald_elf_replace_elf::Section| s.kind == SHT_RELA && s.flags & SHF_ALLOC != 0;
        for section in image.elf.sections.iter().filter(loaded) {
            let table = section.bytes(image.elf.data).ok_or(Miss::Unreadable)?;
            let read = |rows: &[u8]| -> Vec<Rela> {
                let rows = rows.as_chunks::<{ bald_elf_replace_elf::RELA_SIZE }>().0.iter();
                rows.filter(|row| words.contains_key(&u64::from_le_bytes(*row.first_chunk().unwrap_or(&[0; 8]))))
                    .filter_map(|row| Rela::read(row, 0))
                    .collect()
            };
            told.extend(
                par.chunks(table, bald_elf_replace_elf::RELA_SIZE << 12).flat_map_iter(read).collect::<Vec<_>>(),
            );
        }
        for rela in told {
            // (Two of one word are for the loader to sort out.)
            let Some((was, now, index)) = words.remove(&rela.offset) else { return Err(Miss::Unreadable) };
            if rela.kind == kinds.relative && rela.sym == 0 && rela.addend as u64 == was {
                pointers.words.push((rela.offset, now));
                if let Some((offset, _)) = held(rela.offset).filter(|&(_, held)| held == was) {
                    pointers.fields.push((offset, now.to_le_bytes().to_vec()));
                }
                continue;
            }
            // The loader asks for a shared library's export by name.
            let export = image.dynsym.and_then(|table| {
                let symbols = image.elf.bytes(table)?;
                bald_elf_replace_elf::Symbol::read(symbols, rela.sym as usize * bald_elf_replace_elf::SYMBOL_SIZE)
            });
            let export = export.filter(|symbol| rela.sym != 0 && symbol.in_section());
            let bound = [kinds.symbolic, kinds.glob_dat, kinds.jump_slot].contains(&rela.kind);
            if !bound || export.is_none_or(|symbol| symbol.value.wrapping_add_signed(rela.addend) != was) {
                return Err(Miss::Unproven(index));
            }
        }
        if words.is_empty() {
            return Ok(());
        }
        // What is left is packed.
        for rela in bald_elf_replace_relr::relatives(image, kinds.relative) {
            if let Some((was, now, index)) = words.remove(&rela.offset) {
                if rela.addend as u64 != was {
                    return Err(Miss::Unproven(index));
                }
                pointers.words.push((rela.offset, now));
            }
        }
        match words.values().next() {
            Some(&(_, _, index)) => Err(Miss::Unproven(index)),
            None => Ok(()),
        }
    }
}

/// What a pointer to each function that has a jump is, once `plan` is made
/// of the `changed` objects, and what points to one it moves. Refuses with
/// the names of a function where that is not known of every pointer:
/// whatever names one is then laid out again, which it is already of the
/// `movable`. `aliased` has another name the link itself defined.
pub fn pointers(
    par: &bald_par::Par,
    image: &Image<'_>,
    shelf: &Shelf<'_, '_, '_>,
    changed: &[Changed<'_>],
    plan: &Plan,
    (movable, aliased): (&FxHashSet<Vec<u8>>, &FxHashSet<Vec<u8>>),
) -> Result<Pointers, Refused> {
    shelf.moved.take();
    if plan.thunks.is_empty() && image.pinned.is_empty() {
        return Ok(Pointers::default());
    }
    let machine = image.machine.ok_or("the image's machine is not re-placed")?;
    let mut pointers = Pointers::default();
    pointers.bodies.extend(image.pinned.iter().map(|(name, &(_, body))| (name.clone(), body)));
    let thunks: FxHashMap<u64, u64> = plan.thunks.iter().copied().collect();
    let mut moves = Vec::new();
    for (name, pinned) in plan.defined.iter().flatten() {
        let now = thunks.get(&pinned.address).copied();
        let was = image.pinned.get(name).map_or(pinned.address, |&(_, body)| body);
        match now {
            Some(body) => pointers.bodies.insert(name.clone(), body),
            None => pointers.bodies.remove(name),
        };
        let now = now.unwrap_or(pinned.address);
        if was != now && !movable.contains(name) {
            moves.push(Move { name, entry: pinned.address, was, now });
        }
    }
    if moves.is_empty() {
        return Ok(pointers);
    }
    let refused = |index: Option<usize>| {
        let entry = index.map(|index| moves[index].entry);
        let names = moves.iter().filter(|m| entry.is_none_or(|entry| entry == m.entry));
        Refused::Moves(Movement::Addresses(names.map(|m| m.name.to_vec()).collect()))
    };
    if let Some(index) = moves.iter().position(|m| aliased.contains(m.name)) {
        return Err(refused(Some(index)));
    }
    let objects: Vec<_> = changed.iter().map(|c| (&c.object, &c.old)).collect();
    // (Zero-filled thread-locals are at addresses that others have.)
    let loaded = image.elf.sections.iter().filter(|s| s.flags & SHF_ALLOC != 0 && s.kind != SHT_NOBITS);
    let mut sections: Vec<_> = loaded.map(|s| (s.addr, s.size, s.flags & SHF_EXECINSTR != 0)).collect();
    sections.sort_unstable();
    let earlier = shelf.state.iter().flat_map(|state| &state.arrays).filter(|array| array.contributions.is_some());
    let search = Search {
        sections,
        relaid: (&plan.arrays, earlier.map(|array| (array.area.vaddr(), array.area.capacity())).collect()),
        image,
        machine,
        moves: &moves,
        named: Wanted::new(moves.iter().enumerate().map(|(i, m)| (bald_input_name::name_key(shelf.keys, m.name), i))),
        likely: NameFilter::new(moves.iter().map(|m| m.name)),
        names: moves.iter().enumerate().map(|(i, m)| (m.name, i)).collect(),
        replaced: bald_elf_replace_plan::replaced::<false>(&objects),
    };
    let found = search.everywhere(par, shelf, changed);
    let settled = found.and_then(|mut found| {
        let namers = std::mem::take(&mut found.namers);
        search.settle(par, found, &mut pointers).map(|()| namers)
    });
    match settled {
        Ok(namers) => {
            let function = |m: &Move<'_>| MovedFunction { name: m.name.to_vec(), was: m.was, now: m.now };
            shelf.moved.replace(Moved { functions: moves.iter().map(function).collect(), namers });
            Ok(pointers)
        }
        Err(Miss::Unproven(index)) => Err(refused(Some(index))),
        Err(Miss::Unreadable | Miss::Unrecorded) => Err(refused(None)),
    }
}
