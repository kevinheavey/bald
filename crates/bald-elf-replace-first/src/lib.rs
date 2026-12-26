use bald_elf_replace_elf::Segment;
use bald_elf_replace_image::Image;
use bald_elf_replace_room::Room;
use bald_elf_replace_spans::cursor::Area;
use bald_elf_replace_state::{Region, State};
use bald_elf_replace_state_words::Array;
use bald_elf_types::{PT_LOAD, SHF_ALLOC, SHT_NOBITS, SHT_NULL};

const KIB: u64 = 1 << 10;
const MIB: u64 = 1 << 20;

/// Room for `size` bytes to change in: at least `most`, or four times as
/// much as there is where that is less, but `least`. The two-object program
/// got four megabytes. What a full link just placed still fits, moved whole
/// a few times.
fn some(size: u64, least: u64, most: u64) -> u64 {
    size.saturating_mul(4).clamp(least, most)
}

fn align(value: u64, to: u64) -> Option<u64> {
    value.div_ceil(to).checked_mul(to)
}

fn section_size(image: &Image<'_>, name: &[u8]) -> u64 {
    image.elf.find(name).map_or(0, |i| image.elf.sections[i].size)
}

/// The next free address and file offset.
struct At(u64, u64);

impl At {
    /// Above every segment and past the first `file_len` bytes of the file, with
    /// a page between, and the page size.
    fn past(segments: &[Segment], file_len: u64) -> Option<(Self, u64)> {
        let mut page = 0x1000;
        let mut loaded = 0;
        for segment in segments.iter().filter(|s| s.kind == PT_LOAD) {
            page = page.max(segment.align);
            loaded = loaded.max(segment.vaddr.checked_add(segment.memsz)?);
        }
        Some((Self(align(loaded, page)?.checked_add(page)?, align(file_len, page)?), page))
    }

    fn take(&mut self, capacity: u64, align_to: u64) -> Option<Area> {
        let capacity = align(capacity, align_to)?;
        let area = Area::new(self.0, self.1, 0, capacity)?;
        self.0 = area.end();
        self.1 += capacity;
        Some(area)
    }
}

/// The bytes of constants and of data that the objects of an edit have.
#[derive(Clone, Copy, Default)]
pub struct Edit {
    pub constants: u64,
    pub data: u64,
}

impl Edit {
    /// What the sections of `object` add, wherever a patch places them.
    pub fn add(&mut self, object: &bald_elf_replace_elf::Elf<'_>) {
        use bald_elf_types::{SHF_EXECINSTR, SHF_TLS, SHF_WRITE};
        for section in object.sections.iter().filter(|s| s.flags & (SHF_ALLOC | SHF_EXECINSTR | SHF_TLS) == SHF_ALLOC) {
            let of = if section.flags & SHF_WRITE == 0 { &mut self.constants } else { &mut self.data };
            *of = of.saturating_add(section.size);
        }
    }

    /// Room for the edit and some more of its size (each takes new room): a file that is made part of a program anew by each build, as
    /// llama.cpp's web page is, is 2.8 MB of constants in a program that would leave room for one.
    fn room(size: u64) -> u64 {
        size.saturating_mul(6)
    }
}

/// A fresh state: three segments above the image, each with room for the
/// image's own share of what they hold to grow by a quarter, and [`some`] more
/// in a small image, or for an `edit` that has more.
///
/// `room` is where the full link left room that the loader protects after
/// relocation (`bald_elf_replace_room`), if it did: no segment, but the end
/// of the image's own global offset table. And the room it left after the
/// unwind records, their table and the dynamic relocations, which then
/// stay where they are.
pub fn first(image: &Image<'_>, generation: [u8; 16], file_len: u64, room: Room, edit: Edit) -> Option<State> {
    let relro = if let Some(p) = room.protected
        && let Some(offset) = image.elf.offset_of(p.address)
    {
        Area::new(p.address, offset, 0, p.capacity)?
    } else {
        Area::default()
    };
    let unwind = room.unwind.and_then(|capacities| unwind(image, capacities));
    // The names grow where they are when nothing a patch keeps follows them.
    let names = names(image);
    let reserved = names.as_ref().map_or(Some(0), |region| region.offset.checked_add(region.capacity))?;
    let (mut at, page) = At::past(&image.elf.segments, file_len.max(reserved))?;
    let text = section_size(image, b".text");
    // An object without function sections moves its whole text.
    let code = at.take((text / 2).max(some(text, MIB / 2, 2 * MIB)), page)?;
    // The read-only segment: the moved tables, then constants.
    let start = (at.0, at.1);
    let doubled = |size: u64, slack| size.checked_mul(2)?.checked_add(slack);
    let (eh_frame, eh_frame_hdr) = match unwind {
        Some(areas) => areas,
        None => (
            at.take(doubled(section_size(image, b".eh_frame"), MIB / 4)?, 16)?,
            at.take(doubled(section_size(image, b".eh_frame_hdr"), MIB / 16)?, 16)?,
        ),
    };
    let rela_dyn = match room.relocations.and_then(|capacity| in_room(image, b".rela.dyn", capacity.0.get())) {
        Some(area) => area,
        None => at.take(doubled(section_size(image, b".rela.dyn"), MIB / 16)?, 16)?,
    };
    // The packed ones, where the image has any: small, and rewritten whole.
    let packed = section_size(image, b".relr.dyn");
    let relr = match room.packed.and_then(|capacity| in_room(image, b".relr.dyn", capacity.0.get())) {
        Some(area) => area,
        None => at.take(if packed == 0 { 0 } else { doubled(packed, MIB / 16)? }, 16)?,
    };
    // An array of initializers with no room can still lose entries, and
    // have them again.
    let array = |name: &[u8], capacity: u64| {
        let area = in_room(image, name, capacity.max(section_size(image, name))).unwrap_or_default();
        Array { area, origin_size: area.used(), contributions: None }
    };
    let arrays = [array(b".init_array", room.arrays[0]), array(b".fini_array", room.arrays[1])];
    // A later dynamic-table rewrite takes room from the constants' tail.
    // Ordinary patches keep the original segment sizes and file geometry.
    let dynamic = [at.take(0, 16)?; bald_elf_replace_dynsym::NAMES.len()];
    // Leave twice the moved tables' size when they exceed the constants' reserve.
    // Exception tables are constants too: most of them, in unwinding code.
    let read = section_size(image, b".rodata").checked_add(section_size(image, b".gcc_except_table"))?;
    let reserve = (read / 4).max(some(read, MIB / 4, MIB)).max(Edit::room(edit.constants));
    let sizes = bald_elf_replace_dynsym::NAMES.map(|name| section_size(image, name));
    let tables = sizes
        .into_iter()
        .filter(|&size| size != 0)
        .try_fold(0u64, |sum, size| sum.checked_add(doubled(size, 2 * bald_elf_replace_dynsym::arena::slack(size))?))?;
    let constants = at.take(if tables > reserve / 2 { reserve.checked_add(tables)? } else { reserve }, 16)?;
    let read_only = align(at.0 - start.0, page)?;
    // Constants follow the tables: their space counts as used.
    let rodata = Area::new(start.0, start.1, constants.vaddr() - start.0, read_only)?;
    at = At(rodata.end(), start.1 + read_only);
    // And what only the loader writes is most of some programs' data.
    let written = [b".data".as_slice(), b".data.rel.ro", b".bss"].map(|name| section_size(image, name));
    let written = written.into_iter().try_fold(0u64, u64::checked_add)?;
    let data = at.take((written / 4).max(some(written, MIB / 16, MIB / 4)).max(Edit::room(edit.data)), page)?;
    Some(State {
        generation,
        output_size: file_len,
        code,
        rodata,
        data,
        relro,
        eh_frame,
        eh_frame_hdr,
        rela_dyn,
        relr,
        arrays,
        dynamic,
        regions: names.into_iter().collect(),
        original_symbols: original_symbols(image),
        empty_abbreviations: None,
        bounds_unused: false,
        imports: Vec::new(),
        shared_ownership: false,
        objects: Vec::new(),
        selected_members: None,
        unchanged: std::sync::Arc::default(),
    })
}

/// A table as an area where the full link wrote it, with the room to
/// `capacity` that it left after: one loaded segment's file bytes all of
/// it, and no other section's.
fn in_room(image: &Image<'_>, name: &[u8], capacity: u64) -> Option<Area> {
    let elf = &image.elf;
    checked_room(&elf.segments, &elf.sections, elf.find(name)?, capacity, elf.data.len() as u64)
}

fn checked_room(
    segments: &[Segment],
    sections: &[bald_elf_replace_elf::Section],
    index: usize,
    capacity: u64,
    file_len: u64,
) -> Option<Area> {
    let table = sections.get(index)?;
    let area = Area::new(table.addr, table.offset, table.size, capacity)?;
    let end = area.end();
    let file_end = table.offset + capacity;
    if table.flags & SHF_ALLOC == 0 || matches!(table.kind, SHT_NOBITS | SHT_NULL) || file_end > file_len {
        return None;
    }
    let mapped = segments.iter().any(|s| {
        s.kind == PT_LOAD && table.addr >= s.vaddr && {
            let delta = table.addr - s.vaddr;
            end - s.vaddr <= s.filesz.min(s.memsz) && s.offset.checked_add(delta) == Some(table.offset)
        }
    });
    // Another section can alias the table's file bytes at a different address.
    // Subtract starts so even an overflowing competing extent cannot disappear.
    let overlaps = |start: u64, end: u64, other: u64, size: u64| other < end && start.saturating_sub(other) < size;
    let occupied = |(i, s): (usize, &bald_elf_replace_elf::Section)| {
        i != index
            && s.kind != SHT_NULL
            && (s.flags & SHF_ALLOC != 0 && overlaps(table.addr, end, s.addr, s.size)
                || s.kind != SHT_NOBITS && overlaps(table.offset, file_end, s.offset, s.size))
    };
    if !mapped || capacity != 0 && sections.iter().enumerate().any(occupied) {
        return None;
    }
    Some(area)
}

/// The unwind records and their search table where the full link wrote
/// them, each with the room to `capacities` that it left after. The
/// records are as far as their lengths go, to a terminator or the end.
fn unwind(image: &Image<'_>, capacities: bald_elf_replace_room::Unwind) -> Option<(Area, Area)> {
    let elf = &image.elf;
    let frame = elf.find(b".eh_frame")?;
    let records = checked_room(&elf.segments, &elf.sections, frame, capacities.frame, elf.data.len() as u64)?;
    let table = in_room(image, b".eh_frame_hdr", capacities.header)?;
    let bytes = elf.bytes(frame)?;
    let records = records.with_used(bald_elf_replace_eh::end(bytes)? as u64)?;
    Some((records, table))
}

/// `.strtab` as a region where the full link wrote it, with room to grow
/// past the end of the file: only its section names and section headers
/// follow it there, and every patch writes those anew elsewhere. A debug
/// build's names are tens of megabytes that the first patch would copy.
fn names(image: &Image<'_>) -> Option<Region> {
    let elf = &image.elf;
    let names = *elf.sections.get(usize::try_from(elf.sections[image.symtab?].link).ok()?)?;
    let end = names.offset.checked_add(names.size)?;
    let follows = |(i, s): (usize, &bald_elf_replace_elf::Section)| {
        i != elf.header.shstrndx && s.kind != SHT_NOBITS && s.size != 0 && s.offset >= end
    };
    if names.size == 0 || elf.header.shoff < end || elf.sections.iter().enumerate().any(follows) {
        return None;
    }
    Some(Region {
        name: b".strtab".to_vec(),
        offset: names.offset,
        size: names.size,
        capacity: names.size.checked_add(names.size / 4)?.checked_add(some(names.size, 16 * KIB, 64 * KIB))?,
        origin: names.offset,
        origin_size: names.size,
    })
}

fn original_symbols(image: &Image<'_>) -> [u64; 5] {
    let Some(table) = image.symtab else {
        return [0; 5];
    };
    let symtab = image.elf.sections[table];
    let strtab = usize::try_from(symtab.link).ok().and_then(|i| image.elf.sections.get(i)).copied().unwrap_or_default();
    [symtab.offset, symtab.size, u64::from(symtab.info), strtab.offset, strtab.size]
}
