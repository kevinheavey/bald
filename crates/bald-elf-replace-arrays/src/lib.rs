//! The arrays of initializers and finalizers (`.init_array`,
//! `.fini_array`), laid out again when an edit gives an object entries,
//! takes its last away or changes how many it has.
//!
//! The loader runs an array's entries in turn, so their order is the
//! link's: each object's go where the object is among the others, after
//! those a priority puts first. A patch keeps the array where the full
//! link put it, in room that link left after it
//! (`bald_layout_unloaded::unwind_room`), and moves the entries that
//! follow a new or a removed one, each with the dynamic relocations of its
//! words. The cache keeps saying where the full link put each entry, so
//! the state says where each is now (`bald_elf_replace_state_words::Array`).
//!
//! Only the loader may know how long an array is: it reads the size from
//! the dynamic table, which the patch writes. The startup code of a static
//! program reads `__init_array_end` instead, whose value is in its
//! instructions; such an image is linked in full.

use bald_elf_replace_elf::{Rela, Writes, span, string};
use bald_elf_replace_image::Image;
use bald_elf_replace_object::Object;
use bald_elf_replace_state::State;
use bald_elf_replace_state_words::{Array, Contribution};
use bald_elf_types::{
    DT_FINI_ARRAY, DT_FINI_ARRAYSZ, DT_INIT_ARRAY, DT_INIT_ARRAYSZ, SHT_FINI_ARRAY, SHT_INIT_ARRAY, STT_SECTION,
};
use bald_par::Par;
use rayon::iter::ParallelIterator as _;
use rustc_hash::FxHashMap;

/// What tells one of the two arrays, in the order `State::arrays` has them.
struct Kind {
    section: u32,
    name: &'static [u8],
    start: i64,
    size: i64,
}

const KINDS: [Kind; 2] = [
    Kind { section: SHT_INIT_ARRAY, name: b".init_array", start: DT_INIT_ARRAY, size: DT_INIT_ARRAYSZ },
    Kind { section: SHT_FINI_ARRAY, name: b".fini_array", start: DT_FINI_ARRAY, size: DT_FINI_ARRAYSZ },
];

const WORD: u64 = 8;

/// The section type of each array, as `State::arrays` has them.
pub const SECTIONS: [u32; 2] = [KINDS[0].section, KINDS[1].section];

/// Where the array is in the image, if the loader alone reads its bounds.
fn extent(image: &Image<'_>, which: usize) -> Result<(u64, u64), String> {
    let kind = &KINDS[which];
    let name = String::from_utf8_lossy(kind.name);
    let mut sections = image.elf.sections.iter().enumerate().filter(|(_, section)| section.kind == kind.section);
    let (Some((index, section)), None) = (sections.next(), sections.next()) else {
        return Err(format!("the image has no one {name} to change"));
    };
    let tags = image.dynamic.as_ref().and_then(|d| Some((d.get(kind.start as u64)?.1, d.get(kind.size as u64)?.1)));
    if image.elf.section_name(index) != Some(kind.name) || tags != Some((section.addr, section.size)) {
        return Err(format!("{name} changes size, which the loader does not read"));
    }
    Ok((section.addr, section.size))
}

/// Fail if something other than the loader may read the array's bounds:
/// a name that delimits it is in the symbol table once an input refers to
/// one.
pub fn resizable(par: &Par, image: &Image<'_>, which: usize) -> Result<(), String> {
    extent(image, which)?;
    let strings = image.symtab.and_then(|table| image.elf.bytes(usize::try_from(image.elf.sections[table].link).ok()?));
    let (Some(symbols), Some(strings)) = (image.symbols(par), strings) else {
        return Err("the image has no symbol table".into());
    };
    let bound = |name: &[u8]| {
        let name = name.strip_prefix(b"__").unwrap_or_default();
        KINDS.iter().any(|kind| name.strip_prefix(&kind.name[1..]).is_some_and(|rest| rest.starts_with(b"_")))
    };
    match par.iter(symbols).any(|symbol| string(strings, symbol.name).is_none_or(bound)) {
        true => Err("code of the program reads where its array of initializers ends".into()),
        false => Ok(()),
    }
}

/// Where each initializer with a priority is now, and which it has: `noted`
/// has them where the full link put them.
pub fn priorities(arrays: Option<&[Array; 2]>, noted: &[(u32, u64, u64)]) -> Vec<(u64, u64)> {
    let now = |address: u64| {
        let there = arrays
            .into_iter()
            .flatten()
            .find_map(|array| array.now(array.area.offset().checked_add(address.checked_sub(array.area.vaddr())?)?));
        // Where one was that is no more, another may be.
        there.unwrap_or(Some(address))
    };
    noted.iter().filter_map(|&(_, address, priority)| Some((now(address)?, priority))).collect()
}

/// An object the patch lays out, or adds sections to.
pub struct Owner<'a> {
    pub object: &'a Object<'a>,
    /// The loaded ranges it leaves (`Old::replaced`).
    pub replaced: &'a [(u64, u64, bool)],
    /// Where each section is of an object laid out again unchanged.
    pub was: Option<&'a FxHashMap<usize, u64>>,
    /// Those of an object that stays, to which sections are added.
    pub present: Option<&'a FxHashMap<usize, u64>>,
    /// The sections the link keeps.
    pub live: &'a [bool],
}

/// The sections of an object the image has, by index.
type At = Option<FxHashMap<usize, u64>>;

impl<'a> Owner<'a> {
    pub fn new(
        object: &'a Object<'a>,
        replaced: &'a [(u64, u64, bool)],
        [was, present]: [&'a At; 2],
        live: &'a [bool],
    ) -> Self {
        Self { object, replaced, was: was.as_ref(), present: present.as_ref(), live }
    }
}

/// What the image's records say of an array.
pub struct Source<'a> {
    pub arrays: &'a [Array; 2],
    /// Each object's part in the array as the full link laid it out.
    pub recorded: &'a dyn Fn(usize) -> Result<Vec<Contribution>, String>,
    /// The place in the link of the object laid out as this one of the
    /// changed ones, by which its entries are ordered.
    pub place: &'a dyn Fn(usize) -> Result<u64, String>,
    /// The link neither sorts nor shuffles an object's sections.
    pub several: bool,
}

/// An array laid out again.
#[derive(Debug, PartialEq, Eq)]
pub struct Relaid {
    which: usize,
    start: u64,
    /// Its size before and now.
    was: u64,
    size: u64,
    /// The unchanged objects' parts that move or stay: old offset, new
    /// offset and size.
    kept: Vec<(u64, u64, u64)>,
    /// Where each section of the objects laid out goes.
    placed: Vec<((usize, usize), u64)>,
    contributions: Vec<Contribution>,
}

impl Relaid {
    /// The part of an unchanged object whose old range has `address`.
    fn part(&self, address: u64) -> Option<(u64, u64, u64)> {
        let offset = address.checked_sub(self.start)?;
        self.kept.iter().copied().find(|&(old, _, size)| old <= offset && offset - old < size)
    }
    fn holds(&self, address: u64) -> bool {
        address.checked_sub(self.start).is_some_and(|offset| offset < self.was)
    }
}

/// Where section `section` of the changed object `object` goes.
pub fn placed(relaid: &[Relaid], object: usize, section: usize) -> Option<u64> {
    relaid.iter().flat_map(|array| &array.placed).find(|&&(key, _)| key == (object, section)).map(|&(_, at)| at)
}

/// Where what an unchanged object has at `address` is now.
pub fn now(relaid: &[Relaid], address: u64) -> u64 {
    let moved = relaid.iter().find_map(|array| array.part(address));
    moved.map_or(address, |(old, new, _)| address - old + new)
}

/// Whether `address` is in an array laid out again, all of which
/// [`commit`] and the objects laid out write.
pub fn holds(relaid: &[Relaid], address: u64) -> bool {
    relaid.iter().any(|array| array.holds(address))
}

/// Whether the dynamic relocations at `address` go: the entry there has
/// moved, or is no more.
pub fn gone(relaid: &[Relaid], address: u64) -> bool {
    let array = relaid.iter().find(|array| array.holds(address));
    array.is_some_and(|array| array.part(address).is_none_or(|(old, new, _)| old != new))
}

/// Lay out again each array in which the `owners` have other entries than
/// they had: none, where each of theirs goes where it was.
pub fn relay(
    par: &Par,
    image: &Image<'_>,
    owners: Vec<Owner<'_>>,
    source: Option<&Source<'_>>,
) -> Result<Vec<Relaid>, String> {
    let mut relaid = Vec::new();
    for which in 0..KINDS.len() {
        let Some(changes) = changes(image, &owners, which, source.is_none_or(|source| source.several)) else {
            continue;
        };
        let source = source.ok_or("nothing says how the array of initializers is ordered")?;
        if !source.several {
            return Err("a link that sorts or shuffles sections orders its initializers afresh".into());
        }
        resizable(par, image, which)?;
        let (start, size) = extent(image, which)?;
        let array = &source.arrays[which];
        if (array.area.vaddr(), array.area.used()) != (start, size) {
            return Err("the records of the array of initializers are another's".into());
        }
        let contributions = match &array.contributions {
            Some(contributions) => contributions.clone(),
            None => (source.recorded)(which)?,
        };
        let new = merge(which, (start, size), contributions, changes, source.place)?;
        if new.size > array.area.capacity() {
            return Err(format!(
                "{} has no room left for {} bytes",
                String::from_utf8_lossy(KINDS[which].name),
                new.size
            ));
        }
        unnamed(par, image, &new)?;
        relaid.push(new);
    }
    Ok(relaid)
}

/// An entry that stays where it is among the others.
struct Stay {
    at: u64,
    owner: (usize, usize),
}

/// What the owners do to an array.
#[derive(Default)]
struct Changes {
    stay: Vec<Stay>,
    /// The ranges the owners have, which are laid out again.
    had: Vec<(u64, u64)>,
    /// Sections that go where their object is in the link, with their sizes.
    come: Vec<((usize, usize), u64)>,
    /// One of those is ordered by more than its object's place.
    prioritized: bool,
}

/// `None` if every entry the owners have goes where one of theirs was.
fn changes(image: &Image<'_>, owners: &[Owner<'_>], which: usize, several: bool) -> Option<Changes> {
    let kind = &KINDS[which];
    let within = |&&(at, size, _): &&(u64, u64, bool)| {
        let meets = |section: &bald_elf_replace_elf::Section| {
            at < section.addr.saturating_add(section.size) && section.addr < at.saturating_add(size)
        };
        size != 0 && image.elf.sections.iter().any(|section| section.kind == kind.section && meets(section))
    };
    let mut changes = Changes::default();
    let mut resized = false;
    for (k, owner) in owners.iter().enumerate() {
        let sections = &owner.object.elf.sections;
        let there = |i: usize| owner.present.is_some_and(|present| present.contains_key(&i));
        let laid = |i: usize| owner.live[i] && !owner.object.ignored_by_patch(i) && !there(i);
        let own: Vec<usize> = (0..sections.len())
            .filter(|&i| sections[i].kind == kind.section && sections[i].size != 0 && laid(i))
            .collect();
        let had: Vec<(u64, u64)> = owner.replaced.iter().filter(within).map(|&(at, size, _)| (at, size)).collect();
        // An object that did not change has the entries it had.
        let mut stay: Vec<(u64, usize)> = own.iter().filter_map(|&i| Some((*owner.was?.get(&i)?, i))).collect();
        if stay.is_empty() {
            stay = bald_elf_replace_own::array_slots(
                &image.elf,
                owner.object,
                (owner.replaced, image.priorities.as_deref()),
                kind.section,
                (&laid, several),
            );
        }
        resized |= stay.len() != own.len() || stay.len() != had.len();
        for &i in own.iter().filter(|&&i| !stay.iter().any(|&(_, section)| section == i)) {
            changes.prioritized |= owner.object.section_name(i) != kind.name;
            changes.come.push(((k, i), sections[i].size));
        }
        changes.stay.extend(stay.into_iter().map(|(at, i)| Stay { at, owner: (k, i) }));
        changes.had.extend(had);
    }
    resized.then_some(changes)
}

/// One part of an array being laid out again.
struct Part {
    /// The link's place, and the section of an object laid out: none for
    /// one with a priority, which goes before the others.
    order: Option<(u64, usize)>,
    /// Where it was.
    old: u64,
    owner: Option<(usize, usize)>,
    contribution: Contribution,
}

/// The array of `size` bytes at `start`, whose parts were `contributions`
/// in turn, with the owners' `changes` made.
fn merge(
    which: usize,
    (start, size): (u64, u64),
    contributions: Vec<Contribution>,
    changes: Changes,
    place: &dyn Fn(usize) -> Result<u64, String>,
) -> Result<Relaid, String> {
    if changes.prioritized {
        return Err("an initializer with a priority goes where the priority puts it".into());
    }
    let whole = |size: u64| size != 0 && size.is_multiple_of(WORD);
    if contributions.iter().map(|part| part.size).sum::<u64>() != size
        || !contributions.iter().map(|part| part.size).chain(changes.come.iter().map(|&(_, size)| size)).all(whole)
    {
        return Err("the array of initializers is not made of the entries on record".into());
    }
    // Those with a priority come first (none is less than any place), then
    // the others as their objects are linked.
    if !contributions.is_sorted_by_key(|part| part.place) {
        return Err("the image's initializers are not in the order of its objects".into());
    }
    let come = changes.come;
    let (mut parts, mut old, mut found) = (Vec::new(), 0, 0);
    for contribution in contributions {
        let (at, length) = (start + old, contribution.size);
        let here = old;
        old += length;
        let had = changes.had.contains(&(at, length));
        found += usize::from(had);
        let stay = changes.stay.iter().find(|stay| stay.at == at);
        let order = |section: usize| contribution.place.map(|place| (place, section));
        match stay {
            Some(stay) => {
                parts.push(Part { order: order(stay.owner.1), old: here, owner: Some(stay.owner), contribution });
            }
            None if had => {}
            None => parts.push(Part { order: order(0), old: here, owner: None, contribution }),
        }
    }
    if found != changes.had.len() {
        return Err("a changed object's initializers are not where the records have them".into());
    }
    // A name of the length of `.init_array.00200` may have no number in it,
    // and then ld.lld gives it no priority: its place is its object's,
    // before the first of the others, and what is added must follow those.
    let first = parts.iter().filter_map(|part| part.contribution.place).min();
    let priorities = parts.iter().any(|part| part.contribution.place.is_none());
    for (owner, size) in come {
        let place = place(owner.0)?;
        if priorities && first.is_none_or(|first| place < first) {
            return Err("an initializer goes first, where one with a priority may be".into());
        }
        // The records do not say which of an unchanged object's sections
        // each part is: one added to it has no place among them.
        if parts.iter().any(|part| part.owner.is_none() && part.contribution.place == Some(place)) {
            return Err("an initializer would be added to an unchanged object's".into());
        }
        let contribution = Contribution { origin: None, size, place: Some(place) };
        parts.push(Part { order: Some((place, owner.1)), old: 0, owner: Some(owner), contribution });
    }
    // (An unchanged object's parts compare equal: they stay in their order.)
    parts.sort_by_key(|part| part.order);
    let mut relaid = Relaid { which, start, was: size, size: 0, kept: vec![], placed: vec![], contributions: vec![] };
    for part in parts {
        match part.owner {
            Some(owner) => relaid.placed.push((owner, start + relaid.size)),
            None => relaid.kept.push((part.old, relaid.size, part.contribution.size)),
        }
        relaid.size += part.contribution.size;
        relaid.contributions.push(part.contribution);
    }
    Ok(relaid)
}

/// Fail if a symbol names an entry of an unchanged object that moves: its
/// code may read the entry where it was.
fn unnamed(par: &Par, image: &Image<'_>, relaid: &Relaid) -> Result<(), String> {
    let moves = |address: u64| relaid.part(address).is_some_and(|(old, new, _)| old != new);
    let Some((table, symbols)) = image.symtab.zip(image.symbols(par)) else {
        return Err("the image has no symbol table".into());
    };
    let names = |symbol: &bald_elf_replace_elf::Symbol| {
        // (`$d` only says that data starts there.)
        symbol.in_section()
            && symbol.kind() != STT_SECTION
            && moves(symbol.value)
            && image.elf.symbol_name(table, *symbol).is_none_or(|name| !name.starts_with(b"$"))
    };
    match par.iter(symbols).any(names) {
        true => Err("an initializer that moves has a name its object may read it by".into()),
        false => Ok(()),
    }
}

/// Write the arrays laid out again, but for the entries of the objects the
/// patch lays out, and note them in `state`. Returns the dynamic
/// relocations of the entries that moved, and the sections' new extents.
pub fn commit(
    par: &Par,
    image: &Image<'_>,
    state: &mut State,
    relaid: &[Relaid],
    writes: &mut Writes,
) -> Result<(Vec<Rela>, Vec<bald_elf_replace_headers::Moved>), String> {
    let (mut moved, mut sections) = (Vec::new(), Vec::new());
    if relaid.is_empty() {
        return Ok((moved, sections));
    }
    // What the loader adds to in each: as records, and packed.
    let relative = image.machine.ok_or("the image's machine is not re-placed")?.kinds().relative;
    let within = |rela: &Rela| relaid.iter().any(|array| array.holds(rela.offset));
    let mut records: Vec<Rela> = image.rela_dyn_in(Some(par)).map(|(_, records)| records).unwrap_or_default();
    records.retain(within);
    records.extend(bald_elf_replace_relr::relatives(image, relative).into_iter().filter(within));
    for array in relaid {
        let kind = &KINDS[array.which];
        let area = state.arrays[array.which].area;
        for &(old, new, size) in array.kept.iter().filter(|&&(old, new, _)| old != new) {
            let bytes = span(image.elf.data, area.offset() + old, size).ok_or("an initializer is not in the file")?;
            writes.put(area.offset() + new, bytes.to_vec());
            let of_part = records.iter().filter(|r| array.part(r.offset) == Some((old, new, size)));
            moved.extend(of_part.map(|rela| Rela { offset: rela.offset - old + new, ..*rela }));
        }
        // What the array no longer covers is room again.
        if let Some(left) = array.was.checked_sub(array.size).filter(|&left| left != 0) {
            writes.put(area.offset() + array.size, vec![0; usize::try_from(left).map_err(|_| "bad array")?]);
        }
        let dynamic = image.dynamic.as_ref().ok_or("the image has no .dynamic")?;
        bald_elf_replace_image_dynamic::tell(|tag| dynamic.get(tag), writes, &[(kind.size, Some(array.size))])
            .map_err(|_| "a dynamic entry is missing")?;
        sections.push((kind.name, (area.vaddr(), area.offset(), array.size)));
        state.arrays[array.which] = Array {
            area: area.with_used(array.size).ok_or("the array of initializers has no room")?,
            origin_size: state.arrays[array.which].origin_size,
            contributions: Some(array.contributions.clone()),
        };
    }
    Ok((moved, sections))
}

/// Make `object`'s record, which the patch leaves alone, say where its
/// entries are now.
pub fn follow(relaid: &[Relaid], object: &mut bald_elf_replace_state::Object) {
    object.ranges.iter_mut().for_each(|range| range.0 = now(relaid, range.0));
    object.present.iter_mut().flatten().for_each(|entry| entry.1 = now(relaid, entry.1));
    object.placed.iter_mut().for_each(|entry| entry.1 = now(relaid, entry.1));
}

#[cfg(test)]
mod tests;
