use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use bald_test_support_base::bald_executable;
use bald_test_support_pe::pe::{P, run};

pub const X64: u16 = 0x8664;
pub const ARM64: u16 = 0xaa64;
pub const CODE: u32 = 0x6010_0020;
pub const READ_ONLY: u32 = 0x4010_0040;
pub const DATA: u32 = 0xc010_0040;
pub const COMDAT: u32 = 0x0000_1000;
pub const REMOVE: u32 = 0x0000_0800;
pub const ADDR64: u16 = 1;
pub const ADDR32NB: u16 = 3;
pub const REL32: u16 = 4;

#[derive(Clone, Copy)]
pub struct Section<'a> {
    name: &'a str,
    data: &'a [u8],
    flags: u32,
    relocations: &'a [(u32, u32, u16)],
}

impl<'a> Section<'a> {
    pub fn new(name: &'a str, data: &'a [u8], flags: u32) -> Self {
        Self { name, data, flags, relocations: &[] }
    }

    pub fn with_relocations(mut self, entries: &'a [(u32, u32, u16)]) -> Self {
        self.relocations = entries;
        self
    }
}

#[derive(Clone, Copy)]
pub struct Symbol<'a> {
    name: &'a str,
    section: i16,
    value: u32,
    class: u8,
    type_code: u16,
    aux: Option<[u8; 18]>,
}

impl<'a> Symbol<'a> {
    pub fn undefined_section(name: &'a str, characteristics: u32) -> Self {
        Self { class: bald_coff_types::IMAGE_SYM_CLASS_SECTION, ..Self::external(name, 0, characteristics) }
    }

    pub fn external(name: &'a str, section: i16, value: u32) -> Self {
        Self { name, section, value, class: 2, type_code: 0, aux: None }
    }

    pub fn function(mut self) -> Self {
        self.type_code = 0x20;
        self
    }

    pub fn local(name: &'a str, section: i16, value: u32) -> Self {
        Self { class: 3, ..Self::external(name, section, value) }
    }

    pub fn definition(section_name: &'a str, section: i16, size: u32, selection: u8, parent: i16) -> Self {
        let mut aux = [0; 18];
        aux[..4].copy_from_slice(&size.to_le_bytes());
        aux[12..14].copy_from_slice(&parent.to_le_bytes());
        aux[14] = selection;
        Self { aux: Some(aux), ..Self::local(section_name, section, 0) }
    }

    pub fn weak(name: &'a str, target_index: u32, search: u32) -> Self {
        let mut aux = [0; 18];
        aux[..4].copy_from_slice(&target_index.to_le_bytes());
        aux[4..8].copy_from_slice(&search.to_le_bytes());
        Self { class: 105, aux: Some(aux), ..Self::external(name, 0, 0) }
    }
}

fn put_u32(bytes: &mut [u8], at: usize, value: usize) {
    bytes[at..at + 4].copy_from_slice(&u32::try_from(value).unwrap().to_le_bytes());
}

fn string_offset(strings: &mut Vec<u8>, name: &str) -> usize {
    let offset = strings.len();
    strings.extend_from_slice(name.as_bytes());
    strings.push(0);
    offset
}

// Write the exact fixture bytes so malformed records and unusual flags survive
// unchanged. Relocations use COFF table indices, including auxiliary entries.
pub fn object(machine: u16, sections: &[Section<'_>], symbols: &[Symbol<'_>]) -> Vec<u8> {
    let mut bytes = vec![0; 20 + 40 * sections.len()];
    let mut strings = vec![0; 4];
    bytes[..2].copy_from_slice(&machine.to_le_bytes());
    bytes[2..4].copy_from_slice(&u16::try_from(sections.len()).unwrap().to_le_bytes());
    for (index, section) in sections.iter().enumerate() {
        let at = 20 + index * 40;
        let long_name;
        let name = if section.name.len() > 8 {
            long_name = format!("/{}", string_offset(&mut strings, section.name));
            long_name.as_bytes()
        } else {
            section.name.as_bytes()
        };
        bytes[at..at + name.len()].copy_from_slice(name);
        put_u32(&mut bytes, at + 16, section.data.len());
        if !section.data.is_empty() {
            let data_at = bytes.len();
            put_u32(&mut bytes, at + 20, data_at);
            bytes.extend_from_slice(section.data);
        }
        if !section.relocations.is_empty() {
            let reloc_at = bytes.len();
            put_u32(&mut bytes, at + 24, reloc_at);
            let count = u16::try_from(section.relocations.len()).unwrap();
            bytes[at + 32..at + 34].copy_from_slice(&count.to_le_bytes());
            for &(offset, index, kind) in section.relocations {
                bytes.extend_from_slice(&offset.to_le_bytes());
                bytes.extend_from_slice(&index.to_le_bytes());
                bytes.extend_from_slice(&kind.to_le_bytes());
            }
        }
        bytes[at + 36..at + 40].copy_from_slice(&section.flags.to_le_bytes());
    }

    if !symbols.is_empty() || strings.len() > 4 {
        let table_at = bytes.len();
        put_u32(&mut bytes, 8, table_at);
        for symbol in symbols {
            let mut record = [0; 18];
            if symbol.name.len() <= 8 {
                record[..symbol.name.len()].copy_from_slice(symbol.name.as_bytes());
            } else {
                let name = string_offset(&mut strings, symbol.name);
                put_u32(&mut record, 4, name);
            }
            record[8..12].copy_from_slice(&symbol.value.to_le_bytes());
            record[12..14].copy_from_slice(&symbol.section.to_le_bytes());
            record[14..16].copy_from_slice(&symbol.type_code.to_le_bytes());
            record[16] = symbol.class;
            record[17] = u8::from(symbol.aux.is_some());
            bytes.extend_from_slice(&record);
            if let Some(aux) = symbol.aux {
                bytes.extend_from_slice(&aux);
            }
        }
        let records = (bytes.len() - table_at) / 18;
        put_u32(&mut bytes, 12, records);
        let size = strings.len();
        put_u32(&mut strings, 0, size);
        bytes.extend_from_slice(&strings);
    }
    bytes
}

pub fn write(t: &P, name: &str, machine: u16, sections: &[Section<'_>], symbols: &[Symbol<'_>]) -> PathBuf {
    let path = t.path(name);
    fs::write(&path, object(machine, sections, symbols)).unwrap();
    path
}

pub fn entry(t: &P) -> PathBuf {
    write(t, "entry.obj", X64, &[Section::new(".text", b"\xc3", CODE)], &[Symbol::external("entry", 1, 0)])
}

pub fn directive(t: &P, name: &str, contents: &str) -> PathBuf {
    write(t, name, X64, &[Section::new(".drectve", contents.as_bytes(), 0x0010_0a00)], &[])
}

pub fn link(t: &P, out: &str) -> Command {
    let mut command = Command::new(bald_executable());
    command
        .current_dir(t.dir.path())
        .env("BALD_CACHE", "0")
        .env_remove("LIB")
        .args(["-flavor", "link", "--no-fork", "--threads=1"])
        .arg(format!("/out:{out}"));
    command
}

pub fn console(t: &P, out: &str) -> Command {
    let mut command = link(t, out);
    command.args(["/entry:entry", "/subsystem:console"]);
    command
}

pub fn archive(t: &P, name: &str, members: &[(&str, &[u8], &[&str])], second_index: bool) -> PathBuf {
    const HEADER: usize = 60;
    fn member(bytes: &mut Vec<u8>, name: &str, data: &[u8]) {
        let header = format!("{name:<16}{:<12}{:<6}{:<6}{:<8}{:<10}\x60\n", 0, 0, 0, 0, data.len());
        assert_eq!(header.len(), HEADER);
        bytes.extend_from_slice(header.as_bytes());
        bytes.extend_from_slice(data);
        if !data.len().is_multiple_of(2) {
            bytes.push(b'\n');
        }
    }

    let symbols: Vec<_> = members
        .iter()
        .enumerate()
        .flat_map(|(index, (_, _, names))| names.iter().map(move |name| (*name, index)))
        .collect();
    let name_bytes: usize = symbols.iter().map(|(name, _)| name.len() + 1).sum();
    let first_size = 4 + 4 * symbols.len() + name_bytes;
    let second_size = 8 + 4 * members.len() + 2 * symbols.len() + name_bytes;
    let padded = |size: usize| HEADER + size.next_multiple_of(2);
    let mut offset = 8 + padded(first_size);
    if second_index {
        offset += padded(second_size);
    }
    let mut offsets = Vec::new();
    for (_, data, _) in members {
        offsets.push(u32::try_from(offset).unwrap());
        offset += padded(data.len());
    }

    let count = u32::try_from(symbols.len()).unwrap();
    let mut first = count.to_be_bytes().to_vec();
    for &(_, index) in &symbols {
        first.extend_from_slice(&offsets[index].to_be_bytes());
    }
    for &(name, _) in &symbols {
        first.extend_from_slice(name.as_bytes());
        first.push(0);
    }
    let mut bytes = b"!<arch>\n".to_vec();
    member(&mut bytes, "/", &first);
    if second_index {
        let mut sorted = symbols;
        sorted.sort_unstable();
        let mut second = u32::try_from(offsets.len()).unwrap().to_le_bytes().to_vec();
        for offset in offsets {
            second.extend_from_slice(&offset.to_le_bytes());
        }
        second.extend_from_slice(&count.to_le_bytes());
        for &(_, index) in &sorted {
            second.extend_from_slice(&u16::try_from(index + 1).unwrap().to_le_bytes());
        }
        for (name, _) in sorted {
            second.extend_from_slice(name.as_bytes());
            second.push(0);
        }
        member(&mut bytes, "/", &second);
    }
    for (name, data, _) in members {
        member(&mut bytes, &format!("{name}/"), data);
    }
    let path = t.path(name);
    fs::write(&path, bytes).unwrap();
    path
}

pub fn link_image(t: &P, out: &str, options: &[&str], inputs: &[&Path]) -> PathBuf {
    run(console(t, out).args(options).args(inputs));
    t.path(out)
}
