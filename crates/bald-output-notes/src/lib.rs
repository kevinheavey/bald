//! The ELF notes and attributes the linker writes itself: merged GNU program
//! properties, RISC-V attributes, package metadata, Android's memory-tagging
//! note and the build ID's note header.
use bald_arithmetic::align_up_pow2 as align_up;
use bald_binary_read::endian::{ByteOrder, Le};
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

pub fn note_offset(outsecs: &[OutputSection], own: &[(OutputSectionId, u64, u64)], section: OutputSectionId) -> usize {
    let relative = own.iter().find(|(id, _, _)| *id == section).map_or(0, |(_, start, _)| *start);
    (outsecs[section].offset + relative).get() as usize
}

pub fn write_notes(out: &mut ImageMut<'_>, layout: NoteLayout<'_>, own: &[(OutputSectionId, u64, u64)]) {
    // Every word of a note is in the target's byte order.
    let big = layout.arch.big_endian();
    let write32 = |out: &mut ImageMut<'_>, at: usize, value: u32| {
        Le::put_at::<u32>(out, at, if big { value.swap_bytes() } else { value });
    };
    // Merged .note.gnu.property contents.
    if let Some(properties) = layout.gnu_property
        && !layout.outsecs[properties.section].is_nobits()
    {
        let o = note_offset(layout.outsecs, own, properties.section);
        write32(out, o, 4); // namesz "GNU\0"
        // Each property is padded to the class's word: 12 bytes in ELF32,
        // 16 in ELF64.
        let size: u64 = properties.value.iter().map(|property| property.encoded_size(layout.arch.is_32bit())).sum();
        write32(out, o + 4, size as u32); // descsz
        write32(out, o + 8, NT_GNU_PROPERTY_TYPE_0);
        out[o + 12..o + 16].copy_from_slice(b"GNU\0");
        let mut p = o + 16;
        for property in properties.value {
            let size = property.encoded_size(layout.arch.is_32bit()) as usize;
            property.encode_into(&mut out[p..p + size], big);
            p += size;
        }
    }
    if let Some(attributes) = layout.riscv_attributes
        && !layout.outsecs[attributes.section].is_nobits()
    {
        let offset = note_offset(layout.outsecs, own, attributes.section);
        out[offset..offset + attributes.value.len()].copy_from_slice(attributes.value);
    }

    // Package metadata note: "FDO" plus the distribution's JSON,
    // NUL-terminated, which is the whole of what the note is.
    if let Some(package) = layout.package
        && !layout.outsecs[package.section].is_nobits()
    {
        let o = note_offset(layout.outsecs, own, package.section);
        let json = package.value;
        write32(out, o, 4); // namesz "FDO\0"
        // GNU counts padding in n_descsz; LLD counts only the bytes and NUL.
        let length = json.len() as u64 + 1;
        write32(out, o + 4, if layout.lld { length } else { align_up(length, 4) } as u32);
        write32(out, o + 8, NT_FDO_PACKAGING_METADATA);
        out[o + 12..o + 16].copy_from_slice(b"FDO\0");
        out[o + 16..o + 16 + json.len()].copy_from_slice(json);
    }

    // Android memory-tagging note: "Android\0" and four bytes
    // saying which mode the loader should run this program in.
    if let Some(memtag) = layout.memtag
        && !layout.outsecs[memtag.section].is_nobits()
    {
        let o = note_offset(layout.outsecs, own, memtag.section);
        write32(out, o, 8); // namesz "Android\0"
        write32(out, o + 4, 4); // descsz
        write32(out, o + 8, NT_ANDROID_TYPE_MEMTAG);
        out[o + 12..o + 20].copy_from_slice(b"Android\0");
        write32(out, o + 20, memtag.value);
    }

    // Build-ID note header (descriptor filled after the file is complete).
    if let Some(build_id) = layout.build_id
        && !layout.outsecs[build_id.section].is_nobits()
    {
        let o = note_offset(layout.outsecs, own, build_id.section);
        write32(out, o, 4); // namesz "GNU\0"
        write32(out, o + 4, build_id.value as u32); // descsz
        write32(out, o + 8, NT_GNU_BUILD_ID); // type
        out[o + 12..o + 16].copy_from_slice(b"GNU\0");
    }
}
