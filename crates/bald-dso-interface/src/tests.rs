use super::{Detail, hash};

/// A part of a section header, a symbol or the like, by its place in the 64-bit record and its width.
#[derive(Clone)]
struct Section {
    name: &'static str,
    kind: u32,
    flags: u64,
    link: u32,
    info: u32,
    align: u64,
    entsize: u64,
    body: Vec<u8>,
}

#[derive(Clone)]
struct Symbol {
    name: u32,
    info: u8,
    other: u8,
    shndx: u16,
    value: u64,
    size: u64,
}

/// A small library: `.dynsym`, `.dynstr`, `.dynamic`, `.text`, `.data`, a build ID and `.comment`.
#[derive(Clone)]
struct Library {
    header: Vec<(usize, u8)>,
    segments: Vec<(u32, u32, u64, u64, u64)>,
    symbols: Vec<Symbol>,
    dynamic: Vec<(u64, u64)>,
    sections: Vec<Section>,
    /// Bytes between sections, which move all of them.
    padding: usize,
}

const DYNSYM: usize = 1;
const DYNSTR: usize = 2;
const DYNAMIC: usize = 3;
const TEXT: usize = 4;
const DATA: usize = 5;
const ID: usize = 6;
const RELRO: usize = 2;

fn section(name: &'static str, kind: u32, flags: u64, align: u64, body: &[u8]) -> Section {
    Section { name, kind, flags, link: 0, info: 0, align, entsize: 0, body: body.to_vec() }
}

fn library() -> Library {
    let function = |name, value| Symbol { name, info: 0x12, other: 0, shndx: TEXT as u16, value, size: 16 };
    let object = |name, info, value| Symbol { name, info, other: 0, shndx: DATA as u16, value, size: 8 };
    Library {
        header: Vec::new(),
        segments: vec![(1, 5, 0, 0x1000, 0x1000), (2, 6, 8, 0, 0), (0x6474_e552, 4, 1, 0x3000, 0x20)],
        symbols: vec![
            Symbol { name: 0, info: 0, other: 0, shndx: 0, value: 0, size: 0 },
            Symbol { name: 0, info: 3, other: 0, shndx: TEXT as u16, value: 0x1000, size: 0 },
            Symbol { name: 1, info: 0x12, other: 0, shndx: 0, value: 0, size: 0 },
            function(3, 0x1010),
            function(5, 0x1030),
            object(7, 0x11, 0x3040),
            object(9, 0x21, 0x3040),
            object(11, 0x11, 0x3008),
        ],
        dynamic: vec![(1, 13), (14, 15), (5, 0x300), (0x1e, 8), (0, 0)],
        sections: vec![
            section("", 0, 0, 0, b""),
            Section { link: 2, info: 2, entsize: 24, ..section(".dynsym", 11, 2, 8, b"") },
            section(".dynstr", 3, 2, 1, b"\0u\0f\0g\0a\0b\0r\0n\0s\0"),
            Section { link: 2, entsize: 16, ..section(".dynamic", 6, 3, 8, b"") },
            section(".text", 1, 6, 16, &[0x90; 64]),
            section(".data", 1, 3, 32, &[1; 128]),
            section(".note.gnu.build-id", 7, 2, 4, b"\x04\0\0\0\x08\0\0\0\x03\0\0\0GNU\0identity"),
            section(".comment", 1, 0x30, 1, b"compiler\0"),
        ],
        padding: 0,
    }
}

impl Library {
    fn write(&self) -> Vec<u8> {
        let mut out = vec![0; 64 + 56 * self.segments.len()];
        let mut sections = self.sections.clone();
        for symbol in &self.symbols {
            let body = &mut sections[DYNSYM].body;
            body.extend(symbol.name.to_le_bytes());
            body.extend([symbol.info, symbol.other]);
            body.extend(symbol.shndx.to_le_bytes());
            body.extend(symbol.value.to_le_bytes());
            body.extend(symbol.size.to_le_bytes());
        }
        for (tag, value) in &self.dynamic {
            sections[DYNAMIC].body.extend(tag.to_le_bytes());
            sections[DYNAMIC].body.extend(value.to_le_bytes());
        }
        let mut names = vec![0];
        let mut heads = Vec::new();
        let count = sections.len();
        sections.push(section(".shstrtab", 3, 0, 1, b""));
        for (index, section) in sections.iter().enumerate() {
            let name = names.len();
            names.extend(section.name.bytes().chain([0]));
            out.resize(out.len().next_multiple_of(8) + 8 * self.padding, 0);
            let at = out.len();
            let body = if index == count { &names } else { &section.body };
            out.extend(body);
            heads.extend((name as u32).to_le_bytes());
            heads.extend(section.kind.to_le_bytes());
            let place = [section.flags, 0x1000 * index as u64 + 64 * self.padding as u64, at as u64, body.len() as u64];
            heads.extend(place.iter().flat_map(|word| word.to_le_bytes()));
            heads.extend(section.link.to_le_bytes());
            heads.extend(section.info.to_le_bytes());
            heads.extend([section.align, section.entsize].iter().flat_map(|word| word.to_le_bytes()));
        }
        out.resize(out.len().next_multiple_of(8), 0);
        let shoff = out.len() as u64;
        out.extend(heads);
        for (index, &(kind, flags, align, vaddr, memsz)) in self.segments.iter().enumerate() {
            let at = 64 + 56 * index;
            let head = |index: usize| shoff as usize + 64 * index;
            // The dynamic segment is where its section is.
            let offset = if kind == 2 { out[head(DYNAMIC) + 24..][..8].to_vec() } else { vec![0; 8] };
            out[at..at + 4].copy_from_slice(&kind.to_le_bytes());
            out[at + 4..at + 8].copy_from_slice(&flags.to_le_bytes());
            out[at + 8..at + 16].copy_from_slice(&offset);
            out[at + 16..at + 24].copy_from_slice(&vaddr.to_le_bytes());
            out[at + 40..at + 48].copy_from_slice(&memsz.to_le_bytes());
            out[at + 48..at + 56].copy_from_slice(&align.to_le_bytes());
        }
        out[..20].copy_from_slice(b"\x7fELF\x02\x01\x01\0\0\0\0\0\0\0\0\0\x03\0\x3e\0");
        for (at, bytes) in [
            (20, &1u32.to_le_bytes()[..]),
            (32, &64u64.to_le_bytes()),
            (40, &shoff.to_le_bytes()),
            (52, &64u16.to_le_bytes()),
            (54, &56u16.to_le_bytes()),
            (56, &(self.segments.len() as u16).to_le_bytes()),
            (58, &64u16.to_le_bytes()),
            (60, &(sections.len() as u16).to_le_bytes()),
            (62, &(count as u16).to_le_bytes()),
        ] {
            out[at..at + bytes.len()].copy_from_slice(bytes);
        }
        for &(at, byte) in &self.header {
            out[at] = byte;
        }
        out
    }

    fn hashes(&self) -> [Option<u128>; 2] {
        let data = self.write();
        [Detail::All, Detail::Ordinary].map(|detail| hash(&data, detail))
    }
}

/// Whether an edit of the library changes its interface, to each detail.
fn changes(edit: impl FnOnce(&mut Library)) -> [bool; 2] {
    let before = library();
    let mut after = before.clone();
    edit(&mut after);
    let (before, after) = (before.hashes(), after.hashes());
    assert!(before.iter().chain(&after).all(Option::is_some), "{before:?} {after:?}");
    [before[0] != after[0], before[1] != after[1]]
}

/// What an edit is, and the edit.
type Edit = (&'static str, fn(&mut Library));

const NEVER: [bool; 2] = [false, false];
const ONLY_ALL: [bool; 2] = [true, false];
const ALWAYS: [bool; 2] = [true, true];

#[test]
fn a_librarys_own_code_and_data_are_not_its_interface() {
    assert_eq!(changes(|_| {}), NEVER);
    assert_eq!(changes(|l| l.sections[TEXT].body[3] = 0xcc), NEVER);
    assert_eq!(changes(|l| l.sections[TEXT].body.extend([0x90; 640])), NEVER);
    assert_eq!(changes(|l| l.sections[DATA].body[3] = 9), NEVER);
    assert_eq!(changes(|l| *l.sections[ID].body.last_mut().unwrap() ^= 1), NEVER);
    assert_eq!(changes(|l| l.sections[ID + 1].body.extend(b"another")), NEVER);
    // Everything moves, and the segments, tables and functions with it.
    assert_eq!(changes(|l| l.padding = 3), NEVER);
    assert_eq!(changes(|l| l.segments[0].4 = 0x5000), NEVER);
    assert_eq!(changes(|l| l.dynamic[2].1 = 0x380), NEVER);
    assert_eq!(changes(|l| l.symbols[4].value = 0x1050), NEVER);
    assert_eq!(changes(|l| l.symbols[1].value = 0x2000), NEVER);
    // Sections that hold no definition, such as the room that Bald leaves for patches.
    assert_eq!(changes(|l| l.sections.push(section(".bald.text", 1, 6, 4096, b""))), NEVER);
    assert_eq!(changes(|l| l.segments.push((1, 6, 0x1000, 0, 0))), NEVER);
    assert_eq!(changes(|l| l.sections[TEXT].align = 64), NEVER);
    // A section before all others gives them other indices.
    assert_eq!(
        changes(|l| {
            l.sections.insert(DATA, section(".rodata", 1, 2, 8, b"12"));
            l.symbols.iter_mut().filter(|s| s.shndx as usize >= DATA).for_each(|s| s.shndx += 1);
        }),
        NEVER
    );
    // Data that moves as far as it is aligned, all its names together.
    assert_eq!(changes(|l| l.symbols[5..7].iter_mut().for_each(|s| s.value = 0x30c0)), NEVER);
}

#[test]
fn a_functions_size_counts_only_for_a_link_that_reads_sizes() {
    assert_eq!(changes(|l| l.symbols[3].size = 20), ONLY_ALL);
    // How far a symbol is aligned beyond its section.
    assert_eq!(changes(|l| l.symbols[5..7].iter_mut().for_each(|s| s.value = 0x3080)), ONLY_ALL);
    assert_eq!(changes(|l| l.symbols[3].value = 0x1011), ONLY_ALL);
}

#[test]
fn each_fact_that_a_link_reads_counts() {
    let edits: &[Edit] = &[
        ("the machine", |l| l.header.push((18, 0xb7))),
        ("the OSABI", |l| l.header.push((7, 3))),
        ("the flags", |l| l.header.push((48, 1))),
        ("a segment's permissions", |l| l.segments[RELRO].1 = 6),
        ("a segment's alignment", |l| l.segments[RELRO].2 = 8),
        ("one more segment", |l| l.segments.push((7, 4, 8, 0, 0))),
        ("the soname", |l| l.dynamic[1].1 = 13),
        ("a needed library", |l| l.dynamic[0].1 = 15),
        ("one more needed library", |l| l.dynamic.insert(1, (1, 15))),
        ("the order of tags", |l| l.dynamic.swap(0, 1)),
        ("a flag", |l| l.dynamic[3].1 = 0),
        ("an unknown tag's value", |l| l.dynamic[2] = (0x6000_0123, 0)),
        ("the number of tags", |l| l.dynamic.push((0, 0))),
        ("a string", |l| l.sections[DYNSTR].body[1] = b'v'),
        ("a definition's name", |l| l.symbols[3].name = 5),
        ("a definition's binding", |l| l.symbols[3].info = 0x22),
        ("a definition's type", |l| l.symbols[3].info = 0x1a),
        ("a definition's visibility", |l| l.symbols[3].other = 3),
        ("a data definition's size", |l| l.symbols[5].size = 4),
        ("a definition's section", |l| l.symbols[5].shndx = ID as u16),
        ("a definition gone", |l| l.symbols[3].shndx = 0),
        ("the order of definitions", |l| l.symbols.swap(3, 4)),
        ("one more definition", |l| l.symbols.push(library().symbols.remove(3))),
        ("a reference's binding", |l| l.symbols[2].info = 0x22),
        ("a reference's type", |l| l.symbols[2].info = 0x10),
        ("a definition's alignment", |l| l.symbols[7].value = 0x3004),
        ("two names of one address apart", |l| l.symbols[6].value = 0x3060),
        ("two functions at one address", |l| l.symbols[4].value = 0x1010),
        ("names of one address in two sections", |l| l.symbols[4].value = 0x3040),
        ("data out of RELRO", |l| l.symbols[7].value = 0x3028),
        ("RELRO over other data", |l| l.segments[RELRO].4 = 0x80),
        ("a section's permissions", |l| l.sections[DATA].flags = 2),
        ("a section's kind", |l| l.sections[TEXT].kind = 14),
        ("a section's alignment", |l| l.sections[DATA].align = 4),
        ("a TLS section", |l| l.sections[DATA].flags = 0x403),
        ("a TLS section without a symbol", |l| l.sections.push(section(".tbss", 8, 0x403, 8, b""))),
        ("a flag of an unknown kind", |l| l.sections[TEXT].flags = 0x1000_0006),
        ("a note's name", |l| l.sections[ID].name = ".note"),
        ("strings of another section", |l| l.sections[DYNSYM].link = TEXT as u32),
        ("the length of a build ID", |l| {
            l.sections[ID].body[4] = 4;
            l.sections[ID].body.truncate(20);
        }),
        ("another note", |l| l.sections[ID].body[8] = 5),
        ("a section of an unknown kind", |l| l.sections.push(section(".odd", 0x6000_0000, 2, 1, b"a"))),
    ];
    for (what, edit) in edits {
        assert_eq!(changes(edit), ALWAYS, "{what}");
    }
    // Nothing of these can be compared by the edits above: they need a section to begin with.
    for (name, kind, flags) in [
        (".gnu.warning.f", 1, 0),
        (".gnu.warning.f", 1, 2),
        (".gnu.version", 0x6fff_ffff, 2),
        (".gnu.hash", 0x6fff_fff6, 2),
        (".gnu.attributes", 0x6fff_fff5, 0),
        (".odd", 1, 0),
        (".eh_frame", 0x7000_0002, 2),
    ] {
        let with = |body: &[u8]| {
            let mut library = library();
            library.sections.push(section(name, kind, flags, 1, body));
            library.hashes()
        };
        let (a, b) = (with(b"a"), with(b"b"));
        assert!(a.iter().chain(&b).all(Option::is_some), "{name}");
        assert!(a[0] != b[0] && a[1] != b[1], "{name}");
    }
}

#[test]
fn symbols_outside_of_sections_count_by_their_whole_value() {
    for (shndx, info) in [(0, 0x12), (0xfff1, 0x11), (0xfff2, 0x11), (0xff02, 0x11), (DATA as u16, 0x16)] {
        let with = |value, size| {
            let mut library = library();
            library.symbols.push(Symbol { name: 1, info, other: 0, shndx, value, size });
            library.hashes()
        };
        let first = with(0x4000, 8);
        for other in [with(0x8000, 8), with(0x4000, 9)] {
            assert!(first[0] != other[0] && first[1] != other[1], "{shndx:x} {info:x}");
        }
    }
}

/// `-gz` compresses the debug information of a library. No link reads that either.
#[test]
fn compressed_debug_information_is_not_the_interface() {
    let with = |name, kind, flags, body: &[u8]| {
        let mut library = library();
        library.sections.push(section(name, kind, flags, 1, body));
        library.hashes()
    };
    const COMPRESSED: u64 = 0x800;
    let plain = library().hashes();
    assert!(plain.iter().all(Option::is_some));
    assert_eq!(with(".debug_info", 1, COMPRESSED, b"a"), plain);
    assert_eq!(with(".debug_str", 1, COMPRESSED | 0x30, b"another"), plain);
    // Loaded sections cannot be compressed, and tables that a link may read are not expected to be.
    for (name, kind, flags) in [(".debug_info", 1, COMPRESSED | 2), (".odd", 1, COMPRESSED), (".strtab", 3, COMPRESSED)]
    {
        let (a, b) = (with(name, kind, flags, b"a"), with(name, kind, flags, b"b"));
        assert!(a.iter().chain(&b).all(Option::is_some), "{name}");
        assert!(a[0] != b[0] && a[1] != b[1], "{name} {flags:x}");
    }
}

#[test]
fn an_unusual_library_has_no_interface() {
    let refused: &[Edit] = &[
        ("no ELF file", |l| l.header.push((0, 0))),
        ("an unknown class", |l| l.header.push((4, 3))),
        ("an unknown byte order", |l| l.header.push((5, 0))),
        ("an unknown version", |l| l.header.push((20, 2))),
        ("a program", |l| l.header.push((16, 2))),
        ("an object", |l| l.header.push((16, 1))),
        ("section headers of another size", |l| l.header.push((58, 65))),
        ("no section headers", |l| l.header.extend([(60, 0), (61, 0)])),
        ("section headers past the end", |l| l.header.push((60, 200))),
        ("section headers out of line", |l| l.header.push((40, 1))),
        ("names in no section", |l| l.header.push((62, 99))),
        ("two symbol tables", |l| l.sections.push(section(".dynsym2", 11, 2, 8, b""))),
        ("two dynamic sections", |l| l.sections.push(section(".dynamic2", 6, 2, 8, b""))),
        ("no dynamic segment", |l| l.segments[1].0 = 4),
        ("two dynamic segments", |l| l.segments.push((2, 6, 8, 0, 0))),
        ("symbols of another size", |l| l.sections[DYNSYM].entsize = 16),
        ("more local symbols than symbols", |l| l.sections[DYNSYM].info = 99),
        ("a global symbol before a local one", |l| l.sections[DYNSYM].info = 4),
        ("a definition in no section", |l| l.symbols[3].shndx = 0x4000),
        ("a definition in a section of a long index", |l| l.symbols[3].shndx = 0xffff),
        ("strings that serve the full symbol table too", |l| {
            l.sections[DYNSTR].flags = 0;
            let mut symtab = section(".symtab", 2, 0, 8, b"");
            symtab.link = DYNSTR as u32;
            l.sections.push(symtab);
        }),
        ("contents of an unused header", |l| l.sections.push(section(".gnu.warning.f", 0, 0, 1, b"careful"))),
        ("a link to no section", |l| l.sections[DYNSYM].link = 99),
        ("part of a table's entry", |l| {
            l.sections.push(Section { entsize: 24, ..section(".rela.dyn", 4, 2, 8, &[0; 25]) });
        }),
    ];
    for (what, edit) in refused {
        let mut library = library();
        edit(&mut library);
        assert_eq!(library.hashes(), [None; 2], "{what}");
    }
}

/// A file cut short, or with any one byte changed, neither fails nor reads outside of the file.
#[test]
fn damage_is_refused_or_told() {
    let data = library().write();
    let whole = hash(&data, Detail::All);
    for length in 0..data.len() {
        assert_eq!(hash(&data[..length], Detail::All), None, "{length}");
    }
    let mut told = 0;
    for at in 0..data.len() {
        for bit in [0, 3, 7] {
            let mut damaged = data.clone();
            damaged[at] ^= 1 << bit;
            told += usize::from(hash(&damaged, Detail::All) != whole);
        }
    }
    assert!(told > data.len(), "{told} of {}", 3 * data.len());
}
