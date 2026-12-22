//! The ELF section-header table as the output rewriters
//! (`--separate-debug-file`, `--gdb-index`) read and write it: an
//! image's headers and section names in either class or byte order, with extended
//! numbering an output of 0xff00 sections or more uses.

use crate::format::Format;
use anyhow::{Context, Result, bail};
use bald_binary_read::{array_end, slice_u64};
use bald_error::implementation::integer_context as int_context;
pub mod format;
use bald_elf_types::{
    PT_LOAD, SHF_ALLOC, SHN_LORESERVE, SHN_XINDEX, SHT_NOBITS, SHT_NULL, SHT_PROGBITS, SHT_REL, SHT_RELA, SHT_STRTAB,
};

pub const EHDR_SIZE: usize = 64;
pub const SHDR_SIZE: usize = 64;

/// One section header, with its name read out of the name table.
pub struct Shdr {
    pub name: Vec<u8>,
    pub sh_type: u32,
    pub sh_flags: u64,
    pub sh_addr: u64,
    pub sh_offset: u64,
    pub sh_size: u64,
    pub sh_link: u32,
    pub sh_info: u32,
    pub sh_addralign: u64,
    pub sh_entsize: u64,
}

/// The parts of a program header the rewriter adjusts.
pub struct Phdr {
    pub p_type: u32,
    pub p_offset: u64,
    pub p_filesz: u64,
}

/// An image's headers, as `parse` reads them.
pub struct Image {
    pub format: Format,
    pub ehdr: Vec<u8>,
    pub phoff: usize,
    pub phdrs: Vec<Phdr>,
    pub shdrs: Vec<Shdr>,
    /// The section-name table, which a rewrite replaces.
    pub shstrndx: usize,
}

impl Phdr {
    /// Whether this is the segment of `section` alone, one that is not
    /// loaded, as `PT_RISCV_ATTRIBUTES` is of `.riscv.attributes`.
    pub fn describes_unloaded(&self, section: &Shdr) -> bool {
        self.p_type != PT_LOAD
            && self.p_filesz != 0
            && section.sh_type != SHT_NOBITS
            && section.sh_flags & SHF_ALLOC == 0
            && (section.sh_offset, section.sh_size) == (self.p_offset, self.p_filesz)
    }
}

impl Image {
    /// Where the file ranges of the loaded segments end.
    pub fn loaded_end(&self) -> Result<u64> {
        self.phdrs.iter().filter(|ph| ph.p_type == PT_LOAD).try_fold(0, |last, ph| {
            let end = ph.p_offset.checked_add(ph.p_filesz).context("ELF program-header file range overflows u64")?;
            Ok(end.max(last))
        })
    }
}

/// Read an image's headers and section names, checking every index and
/// range they hold.
pub fn parse(data: &[u8]) -> Result<Image> {
    let format = Format::parse(data)?;
    let endian = format.endian;
    if data.len() < format.ehdr_size() {
        bail!("truncated ELF header");
    }
    let e_phoff = usize::try_from(format.word(data, format.layout().e_phoff).context("truncated ELF header")?)?;
    let e_shoff = usize::try_from(format.word(data, format.shoff_at()).context("truncated ELF header")?)?;
    let e_phentsize = usize::from(endian.read16(data, format.layout().e_phentsize).context("truncated ELF header")?);
    let e_phnum = usize::from(endian.read16(data, format.layout().e_phnum).context("truncated ELF header")?);
    let e_shentsize = usize::from(endian.read16(data, format.layout().e_shentsize).context("truncated ELF header")?);
    let e_shnum = endian.read16(data, format.shnum_at()).context("truncated ELF header")?;
    let e_shstrndx = endian.read16(data, format.shstrndx_at()).context("truncated ELF header")?;
    if e_shoff == 0 {
        bail!("--separate-debug-file: the output has no section headers");
    }
    if e_shentsize != format.shdr_size() || (e_phnum != 0 && e_phentsize != format.phdr_size()) {
        bail!("--separate-debug-file: unexpected header sizes in the output");
    }
    // Extended numbering: past 0xff00 sections, section 0's sh_size holds
    // the count and its sh_link the name table's index.
    let e_shnum = match e_shnum {
        0 => usize::try_from(
            format
                .word(data, e_shoff.checked_add(format.sh_size_at()).context("section offset overflows")?)
                .context("truncated section header")?,
        )?,
        count => usize::from(count),
    };
    let e_shstrndx = match e_shstrndx {
        SHN_XINDEX => endian
            .read32(data, e_shoff.checked_add(format.sh_link_at()).context("section offset overflows")?)
            .context("truncated section header")? as usize,
        index => usize::from(index),
    };
    if e_shnum == 0 {
        bail!("--separate-debug-file: the output has no section headers");
    }
    array_end(data, e_phoff, e_phnum, format.phdr_size())
        .context("--separate-debug-file: truncated program-header table")?;
    array_end(data, e_shoff, e_shnum, format.shdr_size())
        .context("--separate-debug-file: truncated section-header table")?;
    if e_shstrndx >= e_shnum {
        bail!("--separate-debug-file: invalid section-name table index");
    }
    let phdrs = (0..e_phnum)
        .map(|i| {
            let o = e_phoff + i * format.phdr_size();
            Ok(Phdr {
                p_type: endian.read32(data, o).context("truncated program header")?,
                p_offset: format.word(data, o + format.layout().p_offset).context("truncated program header")?,
                p_filesz: format.word(data, o + format.layout().p_filesz).context("truncated program header")?,
            })
        })
        .collect::<Result<Vec<_>>>()?;
    // Section names come out of the image's own .shstrtab; the rewriter
    // builds a fresh one, because both files drop sections and one of them
    // adds a name.
    let strtab = {
        let o = e_shoff + e_shstrndx * format.shdr_size();
        let off = format.word(data, o + format.layout().sh_offset).context("truncated section-name header")?;
        let size = format.word(data, o + format.sh_size_at()).context("truncated section-name header")?;
        slice_u64(data, off, size).context("section-name table is outside the image")?
    };
    let name_at = |idx: usize| -> Result<Vec<u8>> {
        let tail = strtab.get(idx..).context("section name offset is outside the string table")?;
        let length = tail.iter().position(|&b| b == 0).context("unterminated section name")?;
        Ok(tail[..length].to_vec())
    };
    let shdrs = (0..e_shnum)
        .map(|i| {
            let o = e_shoff + i * format.shdr_size();
            let name_index = usize::try_from(endian.read32(data, o).context("truncated section header")?)
                .map_err(|error| int_context(error, "section-name offset does not fit this host"))?;
            Ok(Shdr {
                name: name_at(name_index)?,
                sh_type: endian.read32(data, o + 4).context("truncated section header")?,
                sh_flags: format.word(data, o + 8).context("truncated section header")?,
                sh_addr: format.word(data, o + format.layout().sh_addr).context("truncated section header")?,
                sh_offset: format.word(data, o + format.layout().sh_offset).context("truncated section header")?,
                sh_size: format.word(data, o + format.layout().sh_size).context("truncated section header")?,
                sh_link: endian.read32(data, o + format.layout().sh_link).context("truncated section header")?,
                sh_info: endian.read32(data, o + format.layout().sh_info).context("truncated section header")?,
                sh_addralign: format
                    .word(data, o + format.layout().sh_addralign)
                    .context("truncated section header")?,
                sh_entsize: format.word(data, o + format.layout().sh_entsize).context("truncated section header")?,
            })
        })
        .collect::<Result<Vec<_>>>()?;
    for shdr in &shdrs {
        if shdr.sh_addralign != 0 && !shdr.sh_addralign.is_power_of_two() {
            bail!("--separate-debug-file: section alignment is not a power of two");
        }
        if shdr.sh_link != 0 && usize::try_from(shdr.sh_link).ok().filter(|&index| index < shdrs.len()).is_none() {
            bail!("--separate-debug-file: invalid linked-section index");
        }
        if matches!(shdr.sh_type, SHT_RELA | SHT_REL)
            && shdr.sh_info != 0
            && usize::try_from(shdr.sh_info).ok().filter(|&index| index < shdrs.len()).is_none()
        {
            bail!("--separate-debug-file: invalid relocation target-section index");
        }
        if !matches!(shdr.sh_type, SHT_NOBITS | SHT_NULL) {
            slice_u64(data, shdr.sh_offset, shdr.sh_size).context("section contents are outside the image")?;
        }
    }
    Ok(Image { format, phoff: e_phoff, ehdr: data[..format.ehdr_size()].to_vec(), phdrs, shdrs, shstrndx: e_shstrndx })
}

/// A section-table row for emission. The name indexes the output string table.
#[derive(Clone, Copy, Default)]
pub struct WireShdr {
    pub name: u32,
    pub sh_type: u32,
    pub flags: u64,
    pub addr: u64,
    pub offset: u64,
    pub size: u64,
    pub link: u32,
    pub info: u32,
    pub align: u64,
    pub entsize: u64,
}

impl WireShdr {
    pub fn append(self, format: Format, out: &mut Vec<u8>) -> Result<()> {
        let Self { name, sh_type, flags, addr, offset, size, link, info, align, entsize } = self;
        let endian = format.endian;
        out.extend_from_slice(&endian.bytes32(name));
        out.extend_from_slice(&endian.bytes32(sh_type));
        for value in [flags, addr, offset, size] {
            format.append_word(out, value)?;
        }
        out.extend_from_slice(&endian.bytes32(link));
        out.extend_from_slice(&endian.bytes32(info));
        for value in [align, entsize] {
            format.append_word(out, value)?;
        }
        Ok(())
    }
}

/// Append the headers a rewritten table ends with: the appended section's,
/// if any, then the section-name table's. Each is `(name, offset, size)`.
pub fn write_trailing_shdrs(
    format: Format,
    out: &mut Vec<u8>,
    appended: Option<(u32, u64, usize)>,
    (shstrtab_name, shstrtab_offset, shstrtab_len): (u32, u64, usize),
) -> Result<()> {
    if let Some((name, offset, len)) = appended {
        WireShdr {
            name,
            sh_type: SHT_PROGBITS,
            offset,
            size: u64::try_from(len).map_err(|e| int_context(e, "ELF extra-section size exceeds u64"))?,
            align: 4,
            ..WireShdr::default()
        }
        .append(format, out)?;
    }
    WireShdr {
        name: shstrtab_name,
        sh_type: SHT_STRTAB,
        offset: shstrtab_offset,
        size: u64::try_from(shstrtab_len).map_err(|e| int_context(e, "ELF section-name table size exceeds u64"))?,
        align: 1,
        ..WireShdr::default()
    }
    .append(format, out)
}

/// How the ELF header and section 0 number a table of `count` headers whose
/// name table is `names`: in `e_shnum` and `e_shstrndx` while they fit
/// below 0xff00, and otherwise in section 0's `sh_size` and `sh_link`.
pub struct Numbering {
    pub e_shnum: u16,
    pub e_shstrndx: u16,
    count: u64,
    names: u32,
}

impl Numbering {
    pub fn new(count: usize, names: usize) -> Result<Self> {
        let count = u64::try_from(count).map_err(|e| int_context(e, "ELF section count exceeds u64"))?;
        let names = u32::try_from(names).map_err(|e| int_context(e, "ELF section-name index exceeds u32"))?;
        let small = |value: u64| u16::try_from(value).ok().filter(|&v| v < SHN_LORESERVE);
        Ok(Self {
            e_shnum: small(count).unwrap_or(0),
            e_shstrndx: small(u64::from(names)).unwrap_or(SHN_XINDEX),
            count,
            names,
        })
    }

    /// Append section 0's header, which carries what the ELF header could
    /// not.
    pub fn write_null(&self, format: Format, out: &mut Vec<u8>) -> Result<()> {
        let size = if self.e_shnum == 0 { self.count } else { 0 };
        let link = if self.e_shstrndx == SHN_XINDEX { self.names } else { 0 };
        WireShdr { sh_type: SHT_NULL, size, link, ..WireShdr::default() }.append(format, out)
    }
}

/// Set the appended `.debug_names` section's flags and alignment.
pub fn set_debug_names_metadata(data: &mut [u8], flags: u64, align: u64) -> Result<()> {
    let image = parse(data)?;
    let index = image
        .shdrs
        .iter()
        .position(|section| section.name == b".debug_names")
        .context("missing appended ELF section")?;
    let format = image.format;
    let table = usize::try_from(format.word(data, format.shoff_at()).context("truncated ELF header")?)?;
    let at = table
        .checked_add(index.checked_mul(format.shdr_size()).context("ELF section offset overflows")?)
        .context("ELF section offset overflows")?;
    for (field, value) in [(format.layout().sh_flags, flags), (format.layout().sh_addralign, align)] {
        let bytes = format.word_bytes(value)?;
        let start = at.checked_add(field).context("ELF section field overflows")?;
        data.get_mut(start..start + bytes.len()).context("truncated ELF section header")?.copy_from_slice(&bytes);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{Numbering, WireShdr, parse};
    use crate::format::Format;
    use bald_binary_read::endian::Endian;
    use bald_elf_types::{SHT_NULL, SHT_STRTAB};

    #[test]
    fn wire_header_writes_named_fields_in_both_classes_and_orders() {
        let row = WireShdr {
            name: 1,
            sh_type: 2,
            flags: 3,
            addr: 4,
            offset: 5,
            size: 6,
            link: 7,
            info: 8,
            align: 9,
            entsize: 10,
        };
        for is64 in [false, true] {
            for endian in [Endian::Little, Endian::Big] {
                let format = Format { is64, endian };
                let mut actual = Vec::new();
                row.append(format, &mut actual).unwrap();
                let mut expected = Vec::new();
                for value in 1..=10 {
                    if is64 && matches!(value, 3..=6 | 9 | 10) {
                        expected.extend_from_slice(&endian.bytes64(u64::from(value)));
                    } else {
                        expected.extend_from_slice(&endian.bytes32(value));
                    }
                }
                assert_eq!(actual, expected);
                let wide = WireShdr { offset: 1 << 32, ..row };
                assert_eq!(wide.append(format, &mut Vec::new()).is_ok(), is64);
            }
        }
    }

    #[test]
    fn extended_numbering_round_trips() {
        for is64 in [false, true] {
            for endian in [Endian::Little, Endian::Big] {
                extended_numbering(Format { is64, endian });
            }
        }
    }

    fn extended_numbering(format: Format) {
        let small = Numbering::new(40, 39).unwrap();
        assert_eq!((small.e_shnum, small.e_shstrndx), (40, 39));
        let count = 0xff01usize;
        let numbering = Numbering::new(count, count - 1).unwrap();
        assert_eq!((numbering.e_shnum, numbering.e_shstrndx), (0, 0xffff));
        let mut elf = vec![0u8; format.ehdr_size()];
        elf[..4].copy_from_slice(b"\x7fELF");
        elf[4] = if format.is64 { 2 } else { 1 };
        elf[5] = if format.endian == Endian::Big { 2 } else { 1 };
        let at = format.layout().e_shentsize;
        elf[at..at + 2].copy_from_slice(&format.endian.bytes16(format.shdr_size() as u16));
        let names = elf.len() as u64;
        elf.extend_from_slice(b"\0.shstrtab\0");
        elf.resize(elf.len().next_multiple_of(8), 0);
        let shoff = elf.len() as u64;
        format.patch_header(&mut elf, shoff, numbering.e_shnum, numbering.e_shstrndx).unwrap();
        numbering.write_null(format, &mut elf).unwrap();
        let mut expected = vec![0; format.shdr_size()];
        let at = if format.is64 { 32 } else { 20 };
        let mut fields = Vec::new();
        format.append_word(&mut fields, count as u64).unwrap();
        fields.extend_from_slice(&format.endian.bytes32((count - 1) as u32));
        expected[at..at + fields.len()].copy_from_slice(&fields);
        assert_eq!(&elf[shoff as usize..], expected);
        for _ in 1..count - 1 {
            WireShdr { sh_type: SHT_NULL, ..WireShdr::default() }.append(format, &mut elf).unwrap();
        }
        WireShdr { name: 1, sh_type: SHT_STRTAB, offset: names, size: 11, align: 1, ..WireShdr::default() }
            .append(format, &mut elf)
            .unwrap();
        let image = parse(&elf).unwrap();
        assert_eq!(image.shdrs.len(), count);
        assert_eq!(image.shstrndx, count - 1);
        assert_eq!(image.shdrs[count - 1].name, b".shstrtab");
    }
}
