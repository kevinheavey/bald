use std::collections::BTreeMap;

use bald_binary_read::endian::{ByteOrder, Le};

const DYNSYM: u32 = 11;
const VERDEF: u32 = 0x6fff_fffd;
const VERSYM: u32 = 0x6fff_ffff;

pub(super) struct Version<'a> {
    pub(super) index: u16,
    pub(super) parents: Vec<&'a [u8]>,
}

pub(super) struct Metadata<'a> {
    pub(super) exports: BTreeMap<&'a [u8], u16>,
    pub(super) versions: BTreeMap<&'a [u8], Version<'a>>,
    pub(super) functions: Vec<&'a [u8]>,
}

fn string(strings: &[u8], offset: u32) -> &[u8] {
    let bytes = &strings[offset as usize..];
    &bytes[..bytes.iter().position(|&byte| byte == 0).expect("terminated ELF name")]
}

pub(super) struct Section<'a> {
    name_offset: u32,
    kind: u32,
    link: usize,
    entry_size: usize,
    pub(super) body: &'a [u8],
}

pub(super) fn sections(data: &[u8]) -> Vec<Section<'_>> {
    assert_eq!(&data[..6], b"\x7fELF\x02\x01", "expected little-endian ELF64");
    let section_offset = Le::get_at::<u64>(data, 40) as usize;
    let section_size = Le::get_at::<u16>(data, 58) as usize;
    let section_count = Le::get_at::<u16>(data, 60) as usize;
    let section = |i| {
        let base = section_offset + i * section_size;
        let header = &data[base..base + section_size];
        let offset = Le::get_at::<u64>(header, 24) as usize;
        let size = Le::get_at::<u64>(header, 32) as usize;
        let kind = Le::get_at::<u32>(header, 4);
        let body = if kind == 8 { &[][..] } else { &data[offset..offset + size] };
        Section {
            name_offset: Le::get_at(header, 0),
            kind,
            link: Le::get_at::<u32>(header, 40) as usize,
            entry_size: Le::get_at::<u64>(header, 56) as usize,
            body,
        }
    };
    (0..section_count).map(section).collect()
}

pub(super) fn named_section<'a>(sections: &'a [Section<'a>], data: &[u8], name: &[u8]) -> Option<&'a [u8]> {
    let strings = sections[Le::get_at::<u16>(data, 62) as usize].body;
    sections.iter().find(|section| string(strings, section.name_offset) == name).map(|section| section.body)
}

pub(super) fn symbols<'a>(sections: &[Section<'a>]) -> BTreeMap<&'a [u8], u64> {
    let mut values = BTreeMap::new();
    for section in sections.iter().filter(|s| s.kind == 2) {
        let strings = sections[section.link].body;
        for symbol in section.body.chunks_exact(section.entry_size) {
            if Le::get_at::<u16>(symbol, 6) != 0 {
                values.insert(string(strings, Le::get_at(symbol, 0)), Le::get_at(symbol, 8));
            }
        }
    }
    values
}

pub(super) fn read(data: &[u8]) -> Metadata<'_> {
    let sections = sections(data);
    let mut exports = BTreeMap::new();
    let mut versions = BTreeMap::new();
    let mut functions = Vec::new();
    for (index, section) in sections.iter().enumerate() {
        if section.kind == DYNSYM {
            let strings = sections[section.link].body;
            let versym = sections.iter().find(|s| s.kind == VERSYM && s.link == index);
            for (symbol_index, symbol) in section.body.chunks_exact(section.entry_size).enumerate() {
                if Le::get_at::<u16>(symbol, 6) != 0 && matches!(symbol[4] >> 4, 1 | 2) {
                    let name = string(strings, Le::get_at(symbol, 0));
                    let version = versym.map_or(1, |s| Le::get_at(s.body, 2 * symbol_index));
                    exports.insert(name, version);
                    if symbol[4] & 15 == 2 && symbol[5] & 3 == 0 {
                        functions.push(name);
                    }
                }
            }
        }
        if section.kind == VERDEF {
            let strings = sections[section.link].body;
            let mut offset = 0;
            while offset < section.body.len() {
                let entry = &section.body[offset..];
                let index = Le::get_at(entry, 4);
                let count = Le::get_at::<u16>(entry, 6);
                let mut auxiliary = Le::get_at::<u32>(entry, 12) as usize;
                let mut names = (0..count).map(|_| {
                    let name = string(strings, Le::get_at(entry, auxiliary));
                    auxiliary += Le::get_at::<u32>(entry, auxiliary + 4) as usize;
                    name
                });
                let name = names.next().expect("version definition name");
                versions.insert(name, Version { index, parents: names.collect() });
                let next = Le::get_at::<u32>(entry, 16) as usize;
                if next == 0 {
                    break;
                }
                offset += next;
            }
        }
    }
    functions.sort_unstable();
    Metadata { exports, versions, functions }
}
