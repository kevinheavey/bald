//! Which of its old places a changed object's sections go to again.
//!
//! A patch keeps a section where it was only if a global name pins it
//! there. The rest (constants, anonymous tables of addresses, static
//! functions) took new room in a patch segment with every patch, though
//! what they had before lay unused: a program whose every edit rebuilds
//! dozens of objects filled a segment in two patches. Nothing outside the
//! object knows where those were, so what the object has now goes where
//! its sections of the same kind were, while it fits.
use bald_elf_replace_copies::entry::Pinned;
use bald_elf_replace_elf::{Elf, Section, Segment};
use bald_elf_replace_object::Object;
use bald_elf_replace_spans::{Own, Taken};
use bald_elf_types::{
    PF_W, PF_X, PT_LOAD, SHF_ALLOC, SHF_EXECINSTR, SHF_MERGE, SHF_TLS, SHF_WRITE, SHT_NOBITS, SHT_PROGBITS,
};

const CODE: usize = 0;
const CONSTANTS: usize = 1;
/// Data the loader protects once it has relocated it.
const RELOCATED: usize = 2;
const DATA: usize = 3;
/// A patch segment's data, none of which is protected.
const PATCHED: usize = 4;
/// Zero-filled data (`.bss`): the loader zeroes it, so only a zero-filled
/// section, which has no bytes to write, goes there. Firedancer's
/// test_inflation_rewards.o has 34 MB of static arrays there, which took
/// new room with each edit of its code until no patch segment had it.
const ZEROED: usize = 5;

/// The kind of place the output section that holds the whole range is:
/// only the plain sections of a default layout, whose order means nothing.
fn kind(image: &Elf<'_>, start: u64, size: u64) -> Option<usize> {
    let end = start.checked_add(size)?;
    let zeroed = |section: &bald_elf_replace_elf::Section| section.kind == SHT_NOBITS && section.flags & SHF_TLS == 0;
    let index = image.sections.iter().position(|section| {
        section.flags & SHF_ALLOC != 0
            && (section.kind == SHT_PROGBITS || zeroed(section))
            && section.addr <= start
            && end <= section.addr.saturating_add(section.size)
    })?;
    if zeroed(&image.sections[index]) {
        let plain = image.section_name(index)? == b".bss" && image.sections[index].flags & SHF_WRITE != 0;
        return plain.then_some(ZEROED);
    }
    let kind = match image.section_name(index)? {
        b".text" | b".bald.text" => CODE,
        b".rodata" | b".gcc_except_table" | b".bald.rodata" => CONSTANTS,
        // The table's own slots are no object's: what is one's there is in
        // the room the link left after them.
        b".data.rel.ro" | b".got" => RELOCATED,
        b".data" => DATA,
        b".bald.data" => PATCHED,
        _ => return None,
    };
    let flags = image.sections[index].flags & (SHF_EXECINSTR | SHF_WRITE);
    let wanted = match kind {
        CODE => SHF_EXECINSTR,
        CONSTANTS => 0,
        _ => SHF_WRITE,
    };
    (flags == wanted).then_some(kind)
}

/// Whether the whole range is plain data that the file has bytes for, of
/// which a patch can clear what it does not use any more.
pub fn clears(image: &Elf<'_>, start: u64, size: u64) -> bool {
    matches!(kind(image, start, size), Some(CONSTANTS | RELOCATED | DATA | PATCHED))
}

/// The places among `ranges` (address, size, executable) that hold no
/// address of `pinned`: a pinned name's section stays, or leaves a jump.
pub fn places(image: &Elf<'_>, ranges: &[(u64, u64, bool)], pinned: impl Iterator<Item = u64>) -> Own {
    let mut pinned: Vec<u64> = pinned.collect();
    pinned.sort_unstable();
    let mut own = Own::default();
    for &(start, size, _) in ranges.iter().filter(|&&(_, size, _)| size != 0) {
        let from = pinned.partition_point(|&address| address < start);
        if pinned.get(from).is_some_and(|&address| address <= start.saturating_add(size)) {
            continue;
        }
        if let Some(kind) = kind(image, start, size) {
            own.give(kind, start, size);
        }
    }
    own
}

/// Where a section stays so that each of its names (`pins`, by offset) keeps
/// its address and room: `held` tells whether one old range has the whole of a
/// range, and nothing `taken` before may meet it.
pub fn stays(
    pins: &[(u64, Pinned)],
    section: &Section,
    segments: &[Segment],
    held: impl Fn(u64, u64) -> bool,
    taken: &Taken,
) -> Option<u64> {
    let &(value, pinned) = pins.first()?;
    let base = pinned.address.wrapping_sub(value);
    let end = base.checked_add(section.size)?;
    let permits = |segment: &Segment| {
        segment.kind == PT_LOAD
            && segment.vaddr <= base
            && end <= segment.vaddr.saturating_add(segment.memsz)
            && (section.flags & SHF_WRITE == 0 || segment.flags & PF_W != 0)
            && (section.flags & SHF_EXECINSTR == 0 || segment.flags & PF_X != 0)
    };
    let keeps = |&(value, pin): &(u64, Pinned)| {
        pin.address == base.wrapping_add(value) && value <= section.size && section.size - value <= pin.room
    };
    let fits = base % section.align.max(1) == 0
        && pins.iter().all(keeps)
        && segments.iter().any(permits)
        && held(base, section.size)
        && !taken.meets(base, section.size);
    fits.then_some(base)
}

/// What a function that moves to `base` leaves at the old addresses of its
/// names (`pins`, by offset): the jumps, each `size` bytes long, by address
/// and target, and the offsets whose names move instead, so that their users
/// are laid out again. Two names of one place (a constructor's) share a jump.
/// `may` tells whether a name may have one, `taken` what is in use by now.
pub fn jumps(
    pins: &[(u64, Pinned)],
    (base, size): (u64, u64),
    may: impl Fn(&(u64, Pinned)) -> bool,
    taken: &Taken,
) -> (Vec<(u64, u64)>, Vec<u64>) {
    let (mut jumps, mut left): (Vec<(u64, u64)>, Vec<u64>) = (Vec::new(), Vec::new());
    for (i, pin) in pins.iter().enumerate() {
        let &(value, Pinned { address, room, .. }) = pin;
        let apart = |&(v, p): &(u64, Pinned)| match p.address < address {
            true => address - p.address >= size,
            false => p.address - address >= size || (p.address == address && v == value),
        };
        if room < size || taken.meets(address, size) || !pins[..i].iter().all(apart) || !may(pin) {
            left.push(value);
        } else if !jumps.iter().any(|&(at, _)| at == address) {
            jumps.push((address, base + value));
        }
    }
    (jumps, left)
}

/// Refuses a section that only a full link can place; tells whether it is zero-filled. `unchanged`: its
/// object is one that the patch does not change, and `told` that such a one may add zero-filled data.
pub fn placeable(section: &Section, name: &[u8], unchanged: bool, told: bool) -> Result<bool, String> {
    let zeroed = section.kind == SHT_NOBITS || name.starts_with(b".bss");
    let writable = section.flags & SHF_WRITE != 0;
    if writable && zeroed && unchanged && !(told && section.kind == SHT_NOBITS && section.size != 0) {
        return Err(format!("an unchanged object's writable data would be added: {}", String::from_utf8_lossy(name)));
    }
    // `ld.lld` refuses the mergeable ones.
    if writable && section.flags & (SHF_EXECINSTR | SHF_MERGE) != 0 {
        return Err("writable sections with code or mergeable data need a full link".into());
    }
    Ok(zeroed)
}

/// The kinds of place a section may go to: a zero-filled one only to
/// zero-filled places, and a `.bss` that has bytes to none. What the loader
/// protects once relocated goes among a patch's data, which stays writable,
/// only if the image is not `guarded`: if it has no such room.
pub fn kinds(section: &Section, name: &[u8], zeroed: bool, guarded: bool) -> &'static [usize] {
    if section.kind == SHT_NOBITS {
        if section.flags & (SHF_TLS | SHF_EXECINSTR) == 0 && section.flags & SHF_WRITE != 0 { &[ZEROED] } else { &[] }
    } else if zeroed {
        &[]
    } else if section.flags & SHF_EXECINSTR != 0 {
        &[CODE]
    } else if section.flags & SHF_WRITE == 0 {
        &[CONSTANTS]
    } else if name.starts_with(b".data.rel.ro") {
        if guarded { &[RELOCATED] } else { &[RELOCATED, PATCHED] }
    } else {
        &[DATA, PATCHED]
    }
}

/// Where a changed object's sections of every kind of initializer go (`array_slots`).
#[inline]
pub fn initializers(
    image: &Elf<'_>,
    object: &Object<'_>,
    ranges: (&[(u64, u64, bool)], Option<Priorities<'_>>),
    kept: (&dyn Fn(usize) -> bool, bool),
) -> Vec<(u64, usize)> {
    let kinds = [bald_elf_types::SHT_INIT_ARRAY, bald_elf_types::SHT_FINI_ARRAY, bald_elf_types::SHT_PREINIT_ARRAY];
    kinds.iter().flat_map(|&kind| array_slots(image, object, ranges, kind, kept)).collect()
}

/// Addresses of initializers, each with its priority.
type Priorities<'a> = &'a [(u64, u64)];

/// What a linker calls the array that initializers of `kind` go to.
fn array_name(kind: u32) -> Option<&'static [u8]> {
    match kind {
        bald_elf_types::SHT_INIT_ARRAY => Some(b".init_array"),
        bald_elf_types::SHT_FINI_ARRAY => Some(b".fini_array"),
        bald_elf_types::SHT_PREINIT_ARRAY => Some(b".preinit_array"),
        _ => None,
    }
}

/// Give each of the object's `own` initializer sections (its priority and
/// its number among `sections`) the place that the `old` one in its turn has
/// (its priority, address and size) in the `array`, which is from an address
/// to another. False, and nothing is given, unless all fit.
fn in_turn(
    old: &[(u64, u64, u64)],
    own: &[(u64, usize)],
    sections: &[Section],
    array: (u64, u64),
    slots: &mut Vec<(u64, usize)>,
) -> bool {
    let fits = |(&(was, at, size), &(now, section)): (&(u64, u64, u64), &(u64, usize))| {
        sections[section].size == size
            && was == now
            && now != bald_elf_replace_zeroed::UNTOLD
            && array.0 <= at
            && at + size <= array.1
            && at % sections[section].align.max(1) == 0
    };
    if old.len() != own.len() || !old.iter().zip(own).all(fits) {
        return false;
    }
    slots.extend(old.iter().zip(own).map(|(&(_, at, _), &(_, section))| (at, section)));
    true
}

/// Where a changed object's initializer sections of `kind` go: the
/// places its old contributions have in the image's array, whose order is
/// the link's. Each section the link keeps (`kept.0`) of the object takes
/// the place of the one before it in turn, when the object has as many as
/// it had, each of the size it was; and more than one only where an
/// object's sections are in the image in its own order (`kept.1`: the
/// link neither sorts nor shuffles them). A C++ object has one for its
/// own initializers and one for each inline variable's. One with a priority
/// takes the place of one of the same name, which `priorities` tells by
/// address (`bald_elf_replace_zeroed::priority`): without those, no section
/// has a place. Returns each address with its section, for those with a
/// priority, for the others, for both or for none.
pub fn array_slots(
    image: &Elf<'_>,
    object: &Object<'_>,
    (replaced, priorities): (&[(u64, u64, bool)], Option<Priorities<'_>>),
    kind: u32,
    (kept, several): (&dyn Fn(usize) -> bool, bool),
) -> Vec<(u64, usize)> {
    let Some(plain) = array_name(kind) else { return Vec::new() };
    let mut arrays = image.sections.iter().filter(|section| section.kind == kind);
    let (Some(array), None) = (arrays.next(), arrays.next()) else {
        return Vec::new();
    };
    let end = array.addr.saturating_add(array.size);
    // An entry with a priority (`.init_array.00200`) runs where its name
    // sorts, and among those of the same name where its object is.
    let Some(priorities) = priorities else { return Vec::new() };
    let priority = |at: u64| priorities.iter().find(|&&(of, _)| of == at).map_or(0, |&(_, priority)| priority);
    let mut old = Vec::new();
    for &(at, size, _) in replaced {
        if size != 0 && at < end && array.addr < at.saturating_add(size) {
            old.push((priority(at), at, size));
        }
    }
    old.sort_unstable();
    let mut own = Vec::new();
    for (i, section) in object.elf.sections.iter().enumerate() {
        if section.kind == kind && section.size != 0 && kept(i) {
            own.push((bald_elf_replace_zeroed::priority(object.section_name(i), plain), i));
        }
    }
    own.sort_unstable();
    if old.len() > 1 && !several {
        return Vec::new();
    }
    // Those without a priority, and those with one: the array may be laid
    // out again for the first, while the others stay.
    let (old, old_named) = old.split_at(old.partition_point(|old| old.0 == 0));
    let (own, own_named) = own.split_at(own.partition_point(|own| own.0 == 0));
    let mut slots = Vec::new();
    let whole = in_turn(old, own, &object.elf.sections, (array.addr, end), &mut slots)
        & in_turn(old_named, own_named, &object.elf.sections, (array.addr, end), &mut slots);
    if !whole && kind == bald_elf_types::SHT_PREINIT_ARRAY {
        return Vec::new();
    }
    slots
}
