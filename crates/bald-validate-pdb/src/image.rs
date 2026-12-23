//! What a PDB has to agree with in a PE file.
use crate::msf::word;
use anyhow::{Context, Result, ensure};

pub struct Section {
    pub start: usize,
    pub size: usize,
}

pub struct Image<'a> {
    pub machine: usize,
    /// The section headers as the file has them.
    pub headers: &'a [u8],
    pub sections: Vec<Section>,
    pub guid: &'a [u8],
    pub age: usize,
    pub path: &'a [u8],
}

impl<'a> Image<'a> {
    pub fn parse(raw: &'a [u8]) -> Result<Self> {
        let header = word::<4>(raw, 60)?;
        ensure!(raw.starts_with(b"MZ") && raw.get(header..header + 4) == Some(b"PE\0\0"), "not a PE file");
        let optional = header + 24;
        let count = word::<2>(raw, header + 6)?;
        let start = optional + word::<2>(raw, header + 20)?;
        let headers = raw.get(start..start + 40 * count).context("truncated section headers")?;
        let mut sections = Vec::new();
        for h in headers.as_chunks::<40>().0 {
            sections.push(Section { start: word::<4>(h, 12)?, size: word::<4>(h, 8)? });
        }
        let wide = word::<2>(raw, optional)? == 0x20b;
        let debug = optional + if wide { 112 } else { 96 } + 8 * 6;
        let (at, size) = (word::<4>(raw, debug)?, word::<4>(raw, debug + 4)?);
        // The loader maps the record, and debuggers read it from the file.
        let file = |address: usize| -> Result<usize> {
            for h in headers.as_chunks::<40>().0 {
                let (start, stored, offset) = (word::<4>(h, 12)?, word::<4>(h, 16)?, word::<4>(h, 20)?);
                if (start..start + stored).contains(&address) {
                    return Ok(offset + address - start);
                }
            }
            anyhow::bail!("debug directory outside the sections")
        };
        ensure!(at != 0 && size.is_multiple_of(28), "expected a debug directory");
        let directory = file(at)?;
        let rows = raw.get(directory..directory + size).context("truncated debug directory")?;
        let mut views = rows.as_chunks::<28>().0.iter().filter(|r| r[12..16] == [2, 0, 0, 0]);
        let row = views.next().context("no CodeView record")?;
        ensure!(views.next().is_none(), "several CodeView records");
        let (size, address, offset) = (word::<4>(row, 16)?, word::<4>(row, 20)?, word::<4>(row, 24)?);
        ensure!(file(address)? == offset, "CodeView file offset");
        let record = raw.get(offset..offset + size).context("truncated CodeView record")?;
        ensure!(record.starts_with(b"RSDS"), "CodeView signature");
        let path = record.get(24..).and_then(|p| p.strip_suffix(&[0])).context("CodeView path extent")?;
        Ok(Self {
            machine: word::<2>(raw, header + 4)?,
            headers,
            sections,
            guid: &record[4..20],
            age: word::<4>(record, 20)?,
            path,
        })
    }
}
