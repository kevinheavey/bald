use anyhow::{Context, Result, bail};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_elf_abi::Shdr;
use bald_elf_types::{SHT_DYNSYM, SHT_GNU_VERNEED, SHT_GNU_VERSYM, SHT_STRTAB};

fn u16_at<const AT: usize>(data: &[u8]) -> u16 {
    Le::get_at::<u16>(data, AT)
}
fn u32_at<const AT: usize>(data: &[u8]) -> u32 {
    Le::get_at::<u32>(data, AT)
}
fn bytes<'a>(data: &'a [u8], section: &Shdr) -> Result<&'a [u8]> {
    let start = usize::try_from(section.sh_offset)?;
    let length = usize::try_from(section.sh_size)?;
    data.get(start..start.checked_add(length).context("section range overflows")?)
        .context("version section is outside the file")
}
fn record(data: &[u8], at: usize) -> Result<&[u8]> {
    data.get(at..at.checked_add(16).context("version offset overflows")?)
        .context("version record is outside its section")
}
fn string(strings: &[u8], offset: u32) -> Result<()> {
    if !strings.get(offset as usize..).is_some_and(|tail| tail.contains(&0)) {
        bail!("version string offset {offset} is outside its string table");
    }
    Ok(())
}
fn verneed(file: &[u8], sections: &[Shdr], header: &Shdr) -> Result<()> {
    let data = bytes(file, header)?;
    let strings = sections.get(header.sh_link as usize).context("invalid verneed string-table link")?;
    if strings.sh_type != SHT_STRTAB {
        bail!("verneed link does not name a string table");
    }
    let strings = bytes(file, strings)?;
    let mut at = 0usize;
    for ordinal in 0..header.sh_info {
        let need = record(data, at)?;
        if u16_at::<0>(need) != 1 {
            bail!("unsupported version dependency revision");
        }
        string(strings, u32_at::<4>(need))?;
        let count = u16_at::<2>(need);
        let offset = u32_at::<8>(need) as usize;
        if count != 0 && offset < 16 {
            bail!("invalid vn_aux offset {offset}");
        }
        let mut aux = at.checked_add(offset).context("vn_aux offset overflows")?;
        for index in 0..count {
            let entry = record(data, aux).context("invalid vn_aux/vna_next offset")?;
            string(strings, u32_at::<8>(entry))?;
            if index + 1 < count {
                let next = u32_at::<12>(entry) as usize;
                if next < 16 {
                    bail!("invalid vna_next offset {next}");
                }
                aux = aux.checked_add(next).context("vna_next offset overflows")?;
            }
        }
        if ordinal + 1 < header.sh_info {
            let next = u32_at::<12>(need) as usize;
            if next < 16 {
                bail!("invalid vn_next offset {next}");
            }
            at = at.checked_add(next).context("vn_next offset overflows")?;
        }
    }
    Ok(())
}

pub fn check(name: &str, data: &[u8], sections: &[Shdr]) -> Result<()> {
    for header in sections {
        if header.sh_type == SHT_GNU_VERSYM
            && !sections.get(header.sh_link as usize).is_some_and(|s| s.sh_type == SHT_DYNSYM)
        {
            bail!("{name}: version symbol section has no symbol table");
        }
        if header.sh_type == SHT_GNU_VERNEED {
            verneed(data, sections, header).with_context(|| format!("{name}: invalid version dependency section"))?;
        }
    }
    Ok(())
}
