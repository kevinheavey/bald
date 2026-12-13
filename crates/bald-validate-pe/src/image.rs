//! Checked PE32+ view. No linker-supplied layout or cache data.
use anyhow::{Context, Result, bail, ensure};
use std::collections::BTreeMap;

pub fn word<const N: usize>(bytes: &[u8], at: usize) -> Result<usize> {
    let mut value = [0; 8];
    value[..N].copy_from_slice(bytes.get(at..at + N).context("truncated PE field")?);
    Ok(usize::try_from(u64::from_le_bytes(value))?)
}

pub struct Section {
    pub start: usize,
    pub bytes: Vec<u8>,
}

pub struct Image {
    pub base: u64,
    pub entry: usize,
    pub dirs: [(usize, usize); 16],
    pub sections: BTreeMap<String, Section>,
    // Records in the image must have distinct owners. In particular a loader
    // write to an IAT slot cannot overlap input literals or unwind records.
    claims: BTreeMap<usize, usize>,
}

impl Image {
    pub fn parse(raw: &[u8], dll: bool, base: u64) -> Result<Self> {
        ensure!(raw.starts_with(b"MZ"), "missing DOS signature");
        let h = word::<4>(raw, 60)?;
        ensure!(h >= 64 && raw.get(h..h + 4) == Some(b"PE\0\0"), "missing PE signature");
        let p = h + 24;
        ensure!(
            word::<2>(raw, h + 4)? == 0x8664 && word::<2>(raw, h + 20)? == 240 && word::<2>(raw, p)? == 0x20b,
            "expected AMD64 PE32+"
        );
        ensure!(word::<2>(raw, h + 22)? == if dll { 0x2022 } else { 0x22 }, "unexpected image characteristics");
        ensure!(word::<8>(raw, p + 24)? as u64 == base && base.is_multiple_of(65536), "image base");
        ensure!(word::<4>(raw, p + 32)? == 4096 && word::<4>(raw, p + 36)? == 512, "section or file alignment");
        ensure!(
            word::<2>(raw, p + 68)? == 3 && word::<2>(raw, p + 70)? & 0x140 == 0x140,
            "expected console, dynamic base and NX"
        );
        ensure!(word::<4>(raw, p + 108)? == 16, "directory count");
        let mut dirs = [(0, 0); 16];
        for (i, d) in dirs.iter_mut().enumerate() {
            *d = (word::<4>(raw, p + 112 + i * 8)?, word::<4>(raw, p + 116 + i * 8)?);
            ensure!((d.0 == 0) == (d.1 == 0), "incomplete directory {i}");
            ensure!(d.0 == 0 || matches!(i, 0 | 1 | 3 | 5 | 6 | 9 | 12), "unsupported directory {i}");
        }
        let n = word::<2>(raw, h + 6)?;
        ensure!((1..=96).contains(&n), "section count");
        // LLD can reserve a sector for sections dropped after layout.
        let table_end = p + 240 + 40 * n;
        let mut file = word::<4>(raw, p + 60)?;
        ensure!(
            file.is_multiple_of(512)
                && file <= table_end.next_multiple_of(512) + 512
                && raw.get(table_end..file).is_some_and(|b| b.iter().all(|&x| x == 0)),
            "header size"
        );
        let mut next = file.next_multiple_of(4096);
        let mut sections = BTreeMap::new();
        for i in 0..n {
            let s = p + 240 + i * 40;
            let name = str::from_utf8(raw.get(s..s + 8).context("section name")?)?.trim_end_matches('\0');
            let flags = match name {
                ".text" => 0x60000020,
                ".data" | ".tls" => 0xc0000040,
                ".rdata" | ".pdata" | ".CRT" => 0x40000040,
                ".reloc" => 0x42000040,
                _ => bail!("unsupported output section {name}"),
            };
            ensure!(word::<4>(raw, s + 36)? == flags, "{name} permissions");
            let size = word::<4>(raw, s + 8)?;
            let start = word::<4>(raw, s + 12)?;
            let len = word::<4>(raw, s + 16)?;
            let offset = word::<4>(raw, s + 20)?;
            ensure!(size > 0 && start == next && size + start <= 512 << 20, "{name} virtual range");
            ensure!(
                len.is_multiple_of(512) && len <= size.next_multiple_of(512) && (len >= size || name == ".data"),
                "{name} raw size"
            );
            ensure!(offset == if len == 0 { 0 } else { file }, "{name} file offset");
            let mut bytes = raw.get(offset..offset + len.min(size)).context("truncated section")?.to_vec();
            bytes.resize(size, 0);
            ensure!(sections.insert(name.to_owned(), Section { start, bytes }).is_none(), "duplicate {name}");
            next = (start + size).next_multiple_of(4096);
            file += len;
        }
        ensure!(file == raw.len() && word::<4>(raw, p + 56)? == next, "file or image extent");
        ensure!(sections.contains_key(".text"), "no code");
        Ok(Self { base, entry: word::<4>(raw, p + 16)?, dirs, sections, claims: BTreeMap::new() })
    }

    pub fn section(&self, name: &str) -> Result<&Section> {
        self.sections.get(name).with_context(|| format!("missing {name}"))
    }

    pub fn bytes(&self, at: usize, len: usize) -> Result<&[u8]> {
        self.sections
            .values()
            .find_map(|s| s.bytes.get(at.checked_sub(s.start)?..)?.get(..len))
            .with_context(|| format!("unmapped RVA {at:#x}+{len}"))
    }

    pub fn read<const N: usize>(&self, at: usize) -> Result<usize> {
        word::<N>(self.bytes(at, N)?, 0)
    }

    pub fn claim(&mut self, name: &str, at: usize, len: usize) -> Result<()> {
        let s = self.section(name)?;
        ensure!(len > 0 && at >= s.start && at + len <= s.start + s.bytes.len(), "{name} range {at:#x}+{len}");
        ensure!(self.claims.range(..at + len).next_back().is_none_or(|(_, end)| *end <= at), "overlap at {at:#x}");
        self.claims.insert(at, at + len);
        Ok(())
    }

    pub fn next_thunk(&self) -> Result<usize> {
        let s = self.section(".text")?;
        let mut start = s.start;
        for (&at, &end) in self.claims.range(s.start..s.start + s.bytes.len()) {
            if let Some(i) = s.bytes[start - s.start..at - s.start].iter().position(|&x| x != 0xcc) {
                return Ok(start + i);
            }
            start = end;
        }
        let i = s.bytes[start - s.start..].iter().position(|&x| x != 0xcc).context("no import thunk")?;
        Ok(start + i)
    }

    pub fn after(&self, name: &str) -> Result<usize> {
        let s = self.section(name)?;
        Ok(self.claims.range(s.start..s.start + s.bytes.len()).next_back().map_or(s.start, |(_, end)| *end))
    }

    pub fn string(&mut self, at: usize, expected: &str) -> Result<()> {
        self.claim(".rdata", at, expected.len() + 1)?;
        ensure!(
            self.bytes(at, expected.len())? == expected.as_bytes() && self.read::<1>(at + expected.len())? == 0,
            "expected string {expected} at {at:#x}"
        );
        Ok(())
    }

    pub fn padding(&self) -> Result<()> {
        for (name, s) in &self.sections {
            let pad = if name == ".text" { 0xcc } else { 0 };
            let mut cursor = s.start;
            for (&at, &end) in self.claims.range(s.start..s.start + s.bytes.len()) {
                ensure!(
                    s.bytes[cursor - s.start..at - s.start].iter().all(|&b| b == pad),
                    "unclaimed {name} bytes after {cursor:#x}"
                );
                cursor = end;
            }
            ensure!(s.bytes[cursor - s.start..].iter().all(|&b| b == pad), "unclaimed {name} tail after {cursor:#x}");
        }
        Ok(())
    }
}
