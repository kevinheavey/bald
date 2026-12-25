use bald_elf_replace_elf::{SECTION_SIZE, Section, Writes};
use bald_elf_replace_image::Image;
use bald_elf_replace_spans::cursor::Area;
use bald_elf_replace_state::State;
use bald_elf_types::{
    PT_LOAD, SHF_ALLOC, SHF_EXECINSTR, SHF_INFO_LINK, SHF_TLS, SHF_WRITE, SHN_ABS, SHN_LORESERVE, SHT_FINI_ARRAY,
    SHT_INIT_ARRAY, SHT_NOBITS, SHT_PROGBITS, SHT_REL, SHT_RELA,
};

const AREA_NAMES: [&[u8]; 3] = [b".bald.text", b".bald.rodata", b".bald.data"];

/// Rebuilt symbol and string tables.
pub struct Symbols {
    pub symtab: Vec<u8>,
    /// How much of the image's `.strtab` stays, from its start, and the
    /// names that follow it.
    pub names_kept: u64,
    pub names_added: Vec<u8>,
    pub first_global: u32,
    /// Whether the image needs the GNU ABI mark: for a GNU link, whether the
    /// table has a symbol only the GNU ABI describes (a unique one, an
    /// indirect function); for LLD's, whether the table or a changed object
    /// has one.
    pub gnu_abi: Option<bool>,
    /// The changed objects' global definitions, as the table has them.
    pub defined: Vec<(Vec<u8>, bald_elf_replace_elf::Symbol)>,
}

/// A moved section: its name, then its address, file offset and size.
pub type Moved = (&'static [u8], (u64, u64, u64));

pub enum Frame {}
pub enum FrameHeader {}
pub enum Rela {}
pub enum Relr {}
pub struct Address(pub u64);
pub struct FileOffset(pub u64);
pub struct ByteLen(pub u64);
pub struct LoadedTable<K> {
    address: Address,
    offset: FileOffset,
    len: ByteLen,
    kind: std::marker::PhantomData<K>,
}
impl<K> LoadedTable<K> {
    pub fn from_area(area: Area, size: u64) -> Self {
        Self::new(Address(area.vaddr()), FileOffset(area.offset()), ByteLen(size))
    }
    pub fn new(address: Address, offset: FileOffset, len: ByteLen) -> Self {
        Self { address, offset, len, kind: std::marker::PhantomData }
    }
    fn parts(&self) -> (u64, u64, u64) {
        (self.address.0, self.offset.0, self.len.0)
    }
}
/// Rebuilt loaded tables: address, file offset, size.
pub struct Tables {
    pub eh_frame: LoadedTable<Frame>,
    pub eh_frame_hdr: LoadedTable<FrameHeader>,
    pub rela_dyn: Option<LoadedTable<Rela>>,
    pub relr: Option<LoadedTable<Relr>>,
    /// The dynamic symbol tables a patch that changed the exports moved.
    pub dynamic: Vec<Moved>,
    /// Current .tdata and .tbss alignment after a template rebuild.
    pub tls_align: Option<(u64, u64)>,
    /// How many libraries `.gnu.version_r` names, if the patch rebuilt it.
    pub versioned: Option<u32>,
}

pub struct Headers {
    pub build_id: Option<(u64, usize)>,
}

/// Where a first patch adds its sections' headers: after those of the loaded
/// sections. `strip` numbers the sections it keeps again, but not in the
/// loader's symbol table, so none may come after one that it removes.
fn first_added(sections: &[Section]) -> usize {
    sections.iter().rposition(|section| section.flags & SHF_ALLOC != 0).map_or(sections.len(), |last| last + 1)
}

/// Whether the patch moves the image's unwind records, whose old copy then
/// has a section of its own.
fn copies_frames(image: &Image<'_>, frames: u64) -> bool {
    image.elf.find(b".eh_frame").is_some_and(|i| image.elf.sections[i].addr != frames)
}

/// How a patch numbers the image's sections: a first one adds its own before
/// those that are not loaded.
pub fn numbers(image: &Image<'_>, state: &State) -> impl Fn(u32) -> u32 + use<> {
    let at = first_added(&image.elf.sections) as u32;
    let added = match image.elf.find(AREA_NAMES[0]) {
        Some(_) => 0,
        None => AREA_NAMES.len() as u32 + u32::from(copies_frames(image, state.eh_frame.vaddr())),
    };
    move |index| if index >= at && index < u32::from(SHN_LORESERVE) { index + added } else { index }
}

/// The patch segments' section indices: after the image's own loaded
/// sections on a first patch, found by name after.
fn area_sections(image: &Image<'_>) -> [u32; 3] {
    let at = first_added(&image.elf.sections) as u32;
    let mut indices = [at, at + 1, at + 2];
    for (n, name) in AREA_NAMES.iter().enumerate() {
        if let Some(i) = image.elf.find(name) {
            indices[n] = i as u32;
        }
    }
    indices
}

/// The section index for a symbol at `address`.
pub fn section_of<'a>(image: &'a Image<'_>, state: &'a State) -> impl Fn(u64) -> u32 + 'a {
    let areas = area_sections(image);
    let original = image.elf.find(b".bald.eh_frame.orig").map(|i| (i as u32, image.elf.sections[i])).or_else(|| {
        // The records a first patch moves leave their copy a section
        // of its own; those that stay where they are have theirs.
        let copied = copies_frames(image, state.eh_frame.vaddr());
        (image.elf.find(b".eh_frame")).map(|i| (if copied { areas[2] + 1 } else { i as u32 }, image.elf.sections[i]))
    });
    let patched = |area: Area, index: u32| (area.vaddr(), area.capacity(), index);
    let first = [
        original.map_or((0, 0, 0), |(index, section)| (section.addr, section.size, index)),
        patched(state.code, areas[0]),
        patched(state.rodata, areas[1]),
        patched(state.data, areas[2]),
    ];
    let arrays = [state.arrays[0].area, state.arrays[1].area];
    move |address| holder(&image.elf.sections, first, arrays, address)
}

/// The index of the section that has `address`: that of the `first` range (its
/// address, size and section) with it, an array of initializers, which may have
/// grown into the room after it, or another of the image's `sections`.
fn holder(sections: &[Section], first: [(u64, u64, u32); 4], arrays: [Area; 2], address: u64) -> u32 {
    let within = |start: u64, size: u64| start <= address && address - start < size;
    for (start, size, index) in first {
        if within(start, size) {
            return index;
        }
    }
    for area in arrays {
        if within(area.vaddr(), area.capacity()) {
            for (i, section) in sections.iter().enumerate() {
                if section.addr == area.vaddr() && matches!(section.kind, SHT_INIT_ARRAY | SHT_FINI_ARRAY) {
                    return i as u32;
                }
            }
        }
    }
    // An address between sections belongs to the last one that ends there.
    let mut ended = u32::from(SHN_ABS);
    for (i, section) in sections.iter().enumerate() {
        if section.flags & SHF_ALLOC == 0 || section.kind == SHT_NOBITS && section.flags & SHF_TLS != 0 {
            continue;
        }
        if within(section.addr, section.size) {
            return i as u32;
        }
        if section.addr < address && address - section.addr == section.size {
            ended = i as u32;
        }
    }
    ended
}

/// An address, a file offset and a size.
type Extent = (u64, u64, u64);

/// Tell the sections (by index) their new places.
fn settle(sections: &mut [Section], places: &[(usize, Extent)]) {
    for &(i, (addr, offset, size)) in places {
        let section = &mut sections[i];
        (section.addr, section.offset, section.size) = (addr, offset, size);
    }
}

/// Put `bytes` in region `name`. Returns its file offset.
fn place(state: &mut State, name: &[u8], bytes: Vec<u8>, writes: &mut Writes) -> u64 {
    let (offset, _) = state.make_room(name, bytes.len() as u64, 4096);
    writes.put(offset, bytes);
    offset
}

pub fn rewrite(
    image: &Image<'_>,
    state: &mut State,
    first: bool,
    tables: &Tables,
    symbols: Symbols,
    writes: &mut Writes,
) -> Result<Headers, String> {
    // GNU links mark the image by what its symbols need (`EI_OSABI`).
    match (symbols.gnu_abi, image.elf.data.get(7)) {
        (Some(true), Some(0)) => writes.put(7, vec![bald_elf_types::ELFOSABI_GNU]),
        (Some(false), Some(&bald_elf_types::ELFOSABI_GNU)) => {
            return Err("the image's GNU ABI mark may go with its last unique symbol".into());
        }
        _ => {}
    }
    let mut sections = image.elf.sections.clone();
    let shstrndx = image.elf.header.shstrndx;
    let mut places = Vec::new();
    let mut set = |name: &[u8], extent: Extent| places.extend(image.elf.find(name).map(|i| (i, extent)));
    set(b".eh_frame", tables.eh_frame.parts());
    for region in &state.regions {
        if region.name.starts_with(b".debug") {
            set(&region.name, (0, region.offset, region.size));
        }
    }
    set(b".eh_frame_hdr", tables.eh_frame_hdr.parts());
    if let Some(rela_dyn) = &tables.rela_dyn {
        set(b".rela.dyn", rela_dyn.parts());
    }
    if let Some(relr) = &tables.relr {
        set(b".relr.dyn", relr.parts());
    }
    for &(name, extent) in &tables.dynamic {
        set(name, extent);
    }
    settle(&mut sections, &places);
    refresh_tls(&mut sections, tables.tls_align, |name| image.elf.find(name));
    if let (Some(count), Some(i)) = (tables.versioned, image.elf.find(b".gnu.version_r")) {
        sections[i].info = count;
    }
    let table = image.symtab.ok_or("the image has no symbol table")?;
    let strings = usize::try_from(sections[table].link).map_err(|_| "bad .symtab")?;
    let symtab_size = symbols.symtab.len() as u64;
    let strtab_size = symbols.names_kept + symbols.names_added.len() as u64;
    sections[table].offset = place(state, b".symtab", symbols.symtab, writes);
    sections[table].size = symtab_size;
    sections[table].info = symbols.first_global;
    // The names kept are in the file already: they move only with the table.
    let (kept_at, names_at) = (sections[strings].offset, state.make_room(b".strtab", strtab_size, 4096).0);
    writes.copy(
        bald_elf_replace_elf::OriginalOffset(kept_at),
        bald_elf_replace_elf::OutputOffset(names_at),
        symbols.names_kept,
    );
    writes.put(names_at + symbols.names_kept, symbols.names_added);
    sections[strings].offset = names_at;
    sections[strings].size = strtab_size;
    // The patch segments' own sections.
    // Its constants follow the tables a first patch moved there, if any.
    let within = |area: &&Area| state.rodata.vaddr() <= area.vaddr() && area.vaddr() < state.rodata.end();
    let areas_moved = [state.eh_frame, state.eh_frame_hdr, state.rela_dyn, state.relr];
    let constants = areas_moved.iter().filter(within).map(|area| area.end()).max().unwrap_or(state.rodata.vaddr());
    // The code starts its segment, so it is aligned as that is. The section
    // follows debug information in the file, which `dwz` shrinks: it refuses
    // a file whose loaded sections would move, but only if that breaks the
    // alignment of one. At 16, it wrote programs that crashed.
    let page = image.elf.segments.iter().filter(|s| s.kind == PT_LOAD).map(|s| s.align).max().unwrap_or(16);
    let extents = [
        (state.code, state.code.vaddr(), SHF_ALLOC | SHF_EXECINSTR, page.max(16)),
        (state.rodata, constants, SHF_ALLOC, 16),
        (state.data, state.data.vaddr(), SHF_ALLOC | SHF_WRITE, 8),
    ];
    let areas = area_sections(image);
    if first {
        let mut added = Vec::with_capacity(AREA_NAMES.len() + 1);
        let mut names = image.elf.bytes(shstrndx).ok_or("bad .shstrtab")?.to_vec();
        for (n, &(area, start, flags, align)) in extents.iter().enumerate() {
            let name = names.len() as u32;
            names.extend_from_slice(AREA_NAMES[n]);
            names.push(0);
            added.push(Section {
                name,
                kind: SHT_PROGBITS,
                flags,
                addr: start,
                offset: area.offset() + (start - area.vaddr()),
                size: 0,
                align,
                ..Section::default()
            });
        }
        if copies_frames(image, tables.eh_frame.address.0)
            && let Some(index) = image.elf.find(b".eh_frame")
        {
            let name = names.len() as u32;
            names.extend_from_slice(b".bald.eh_frame.orig\0");
            added.push(Section { name, ..image.elf.sections[index] });
        }
        let size = names.len() as u64;
        sections[shstrndx].offset = place(state, b".shstrtab", names, writes);
        sections[shstrndx].size = size;
        let number = numbers(image, state);
        for section in &mut sections[1..] {
            section.link = number(section.link);
            if section.flags & SHF_INFO_LINK != 0 || matches!(section.kind, SHT_RELA | SHT_REL) {
                section.info = number(section.info);
            }
        }
        // An index past these is in a table of its own, which stays as it is.
        let narrow = |index: &u16| *index < SHN_LORESERVE - AREA_NAMES.len() as u16 - 1;
        u16::try_from(sections.len()).ok().filter(narrow).ok_or("the image has too many sections to add some")?;
        writes.put(62, (number(shstrndx as u32) as u16).to_le_bytes().to_vec());
        let at = areas[0] as usize;
        sections.splice(at..at, added);
    }
    for (n, &(area, start, _, _)) in extents.iter().enumerate() {
        let section = &mut sections[areas[n] as usize];
        section.size = (area.vaddr() + area.used()).saturating_sub(start);
    }
    let count = sections.len();
    let mut table_bytes = Vec::with_capacity(count * SECTION_SIZE);
    if count >= usize::from(SHN_LORESERVE) {
        sections[0].size = count as u64;
    }
    for section in &sections {
        table_bytes.extend_from_slice(&section.encode());
    }
    let shoff = place(state, b"section headers", table_bytes, writes);
    writes.put(40, shoff.to_le_bytes().to_vec());
    let shnum = u16::try_from(count).ok().filter(|&n| n < SHN_LORESERVE).unwrap_or(0);
    writes.put(60, shnum.to_le_bytes().to_vec());
    let build_id = image.elf.find(b".note.gnu.build-id").and_then(|i| {
        let note = image.elf.sections[i];
        let descsz = bald_elf_replace_elf::u32_at(image.elf.data, usize::try_from(note.offset).ok()? + 4)?;
        let namesz = bald_elf_replace_elf::u32_at(image.elf.data, usize::try_from(note.offset).ok()?)?;
        Some((note.offset + 12 + u64::from(namesz.div_ceil(4) * 4), descsz as usize))
    });
    Ok(Headers { build_id })
}

/// Keep the section headers in sync with a rebuilt TLS template, even
/// when a data-only or zero-fill-only image lacks one of the sections.
#[inline(always)]
pub fn refresh_tls(sections: &mut [Section], alignments: Option<(u64, u64)>, find: impl Fn(&[u8]) -> Option<usize>) {
    if let Some((data, zero)) = alignments {
        for (name, align) in [(b".tdata".as_slice(), data), (b".tbss", zero)] {
            if let Some(i) = find(name) {
                sections[i].align = align;
            }
        }
    }
}
