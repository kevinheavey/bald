//! The ELF notes and attributes the linker writes itself: merged GNU program
//! properties, RISC-V attributes, package metadata, Android's memory-tagging
//! note and the build ID's note header.
use bald_arithmetic::align_up_pow2 as align_up;
use bald_elf_types::{
    Arch, NT_ANDROID_TYPE_MEMTAG, NT_FDO_PACKAGING_METADATA, NT_GNU_BUILD_ID, NT_GNU_PROPERTY_TYPE_0,
};
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_records::GnuProperty;
use bald_parallel_write::image::ImageMut;

#[derive(Clone, Copy)]
pub struct SectionValue<T> {
    section: OutputSectionId,
    value: T,
}

impl<T> SectionValue<T> {
    #[inline]
    pub const fn new(section: OutputSectionId, value: T) -> Self {
        Self { section, value }
    }
}

const _: [(); std::mem::size_of::<Option<(OutputSectionId, u32)>>()] =
    [(); std::mem::size_of::<Option<SectionValue<u32>>>()];
const _: [(); std::mem::size_of::<Option<(OutputSectionId, &'static [u8])>>()] =
    [(); std::mem::size_of::<Option<SectionValue<&'static [u8]>>>()];

#[derive(Clone, Copy)]
pub struct NoteLayout<'a> {
    pub lld: bool,
    pub outsecs: &'a [OutputSection],
    pub gnu_property: Option<SectionValue<&'a [GnuProperty]>>,
    pub riscv_attributes: Option<SectionValue<&'a [u8]>>,
    pub package: Option<SectionValue<&'a [u8]>>,
    pub memtag: Option<SectionValue<u32>>,
    pub build_id: Option<SectionValue<usize>>,
    /// ELFCLASS32 pads program properties to 4 bytes, not 8, and a
    /// big-endian target writes the notes' words big-endian.
    pub arch: Arch,
}

/// The file offset of the note that the linker writes in this section.
pub fn note_offset(outsecs: &[OutputSection], own: &[(OutputSectionId, u64, u64)], section: OutputSectionId) -> usize {
    let at = outsecs[section.index()].offset.get() + own_start(own, section);
    at as usize
}

/// Where the linker's own bytes start in a section.
fn own_start(own: &[(OutputSectionId, u64, u64)], section: OutputSectionId) -> u64 {
    for &(id, start, _) in own {
        if id.index() == section.index() {
            return start;
        }
    }
    0
}

/// The output sections, and the parts of them that the linker writes itself.
#[derive(Clone, Copy)]
struct Places<'a> {
    outsecs: &'a [OutputSection],
    own: &'a [(OutputSectionId, u64, u64)],
}

impl Places<'_> {
    /// `note_offset`, unless the file has no bytes of this section.
    fn find(self, section: OutputSectionId) -> Option<usize> {
        if self.outsecs[section.index()].is_nobits() {
            None
        } else {
            Some(note_offset(self.outsecs, self.own, section))
        }
    }
}

/// Every word of a note is in the target's byte order.
fn put_word(note: &mut Vec<u8>, value: u32, big: bool) {
    let bytes = if big { value.to_be_bytes() } else { value.to_le_bytes() };
    note.extend_from_slice(&bytes);
}

/// The start of a note: the size of its name, the size of its descriptor, its type and its name.
fn head(name: &[u8], size: u32, kind: u32, big: bool) -> Vec<u8> {
    let mut note = Vec::with_capacity(12 + name.len());
    put_word(&mut note, name.len() as u32, big);
    put_word(&mut note, size, big);
    put_word(&mut note, kind, big);
    note.extend_from_slice(name);
    note
}

pub fn write_notes(out: &mut ImageMut<'_>, layout: NoteLayout<'_>, own: &[(OutputSectionId, u64, u64)]) {
    for (at, bytes) in notes(layout, own) {
        out[at..at + bytes.len()].copy_from_slice(&bytes);
    }
}

/// Bytes of the file, and where they start.
type Piece = (usize, Vec<u8>);

/// What `write_notes` writes.
fn notes(layout: NoteLayout<'_>, own: &[(OutputSectionId, u64, u64)]) -> Vec<Piece> {
    let NoteLayout { lld, outsecs, gnu_property, riscv_attributes, package, memtag, build_id, arch } = layout;
    let places = Places { outsecs, own };
    let mut pieces = Vec::new();
    add(&mut pieces, properties_note(arch, places, gnu_property));
    add(&mut pieces, attributes(places, riscv_attributes));
    add(&mut pieces, package_note(arch.big_endian(), lld, places, package));
    add(&mut pieces, memtag_note(arch.big_endian(), places, memtag));
    add(&mut pieces, build_id_note(arch.big_endian(), places, build_id));
    pieces
}

fn add(pieces: &mut Vec<Piece>, piece: Option<Piece>) {
    if let Some(piece) = piece {
        pieces.push(piece);
    }
}

/// Merged .note.gnu.property contents.
fn properties_note(arch: Arch, places: Places<'_>, note: Option<SectionValue<&[GnuProperty]>>) -> Option<Piece> {
    let SectionValue { section, value: properties } = note?;
    let at = places.find(section)?;
    // Each property is padded to the class's word: 12 bytes in ELF32,
    // 16 in ELF64.
    let elf32 = arch.is_32bit();
    let mut size = 0u64;
    for property in properties {
        size += property.encoded_size(elf32);
    }
    let mut bytes = head(b"GNU\0", size as u32, NT_GNU_PROPERTY_TYPE_0, arch.big_endian());
    for property in properties {
        add_property(&mut bytes, property, elf32, arch.big_endian());
    }
    Some((at, bytes))
}

fn add_property(bytes: &mut Vec<u8>, property: &GnuProperty, elf32: bool, big: bool) {
    let start = bytes.len();
    bytes.resize(start + property.encoded_size(elf32) as usize, 0);
    property.encode_into(&mut bytes[start..], big);
}

fn attributes(places: Places<'_>, note: Option<SectionValue<&[u8]>>) -> Option<Piece> {
    let SectionValue { section, value } = note?;
    let at = places.find(section)?;
    Some((at, value.to_vec()))
}

/// Package metadata note: "FDO" plus the distribution's JSON,
/// NUL-terminated, which is the whole of what the note is. The file has zeros there.
fn package_note(big: bool, lld: bool, places: Places<'_>, note: Option<SectionValue<&[u8]>>) -> Option<Piece> {
    let SectionValue { section, value: json } = note?;
    let at = places.find(section)?;
    // GNU counts padding in n_descsz; LLD counts only the bytes and NUL.
    let length = json.len() as u64 + 1;
    let size = if lld { length } else { align_up(length, 4) };
    let mut bytes = head(b"FDO\0", size as u32, NT_FDO_PACKAGING_METADATA, big);
    bytes.extend_from_slice(json);
    Some((at, bytes))
}

/// Android memory-tagging note: "Android\0" and four bytes
/// saying which mode the loader should run this program in.
fn memtag_note(big: bool, places: Places<'_>, note: Option<SectionValue<u32>>) -> Option<Piece> {
    let SectionValue { section, value: mode } = note?;
    let at = places.find(section)?;
    let mut bytes = head(b"Android\0", 4, NT_ANDROID_TYPE_MEMTAG, big);
    put_word(&mut bytes, mode, big);
    Some((at, bytes))
}

/// Build-ID note header (descriptor filled after the file is complete).
fn build_id_note(big: bool, places: Places<'_>, note: Option<SectionValue<usize>>) -> Option<Piece> {
    let SectionValue { section, value: size } = note?;
    let at = places.find(section)?;
    Some((at, head(b"GNU\0", size as u32, NT_GNU_BUILD_ID, big)))
}

#[cfg(test)]
mod tests {
    use super::{GnuProperty, add_property};

    /// `verification/aeneas/NoteBytes.lean` assumes this (`Grows`).
    #[test]
    fn properties_are_appended_with_their_size() {
        let word = GnuProperty::word(0xc000_0002, 3).unwrap();
        let kinds = [
            (GnuProperty::NO_COPY_ON_PROTECTED, [8, 8]),
            (word, [16, 12]),
            (GnuProperty::stack(1, false), [16, 16]),
            (GnuProperty::stack(1, true), [16, 12]),
            (GnuProperty::aarch64_pauth(1, 2), [24, 24]),
        ];
        for (property, sizes) in kinds {
            for (elf32, size) in [false, true].into_iter().zip(sizes) {
                let mut bytes = vec![7; 5];
                add_property(&mut bytes, &property, elf32, false);
                assert_eq!((bytes.len(), &bytes[..5]), (5 + size, [7; 5].as_slice()));
            }
        }
    }
}
