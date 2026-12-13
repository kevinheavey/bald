//! MSF 7 and DBI V70 for a single, unstripped AMD64 CodeView side file.
//! Read only the streams needed to compare PE identity and attribution.
use crate::image::{Image, word};
use anyhow::{Context, Result, ensure};
use bald_validate_coff::{Id, Inputs, archive::Source};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;

fn u16_at(data: &[u8], at: usize) -> Result<usize> {
    word::<2>(data, at)
}
fn u32_at(data: &[u8], at: usize) -> Result<usize> {
    word::<4>(data, at)
}

struct Streams<'a> {
    pages: Vec<&'a [u8]>,
    streams: Vec<(usize, Vec<usize>)>,
}

impl<'a> Streams<'a> {
    fn parse(bytes: &'a [u8]) -> Result<Self> {
        ensure!(bytes.starts_with(b"Microsoft C/C++ MSF 7.00\r\n\x1aDS\0\0\0"), "MSF signature");
        let block = u32_at(bytes, 32)?;
        ensure!(block == 4096 && bytes.len() == block * u32_at(bytes, 40)? && bytes.len() <= 512 << 20, "MSF extent");
        let pages: Vec<_> = bytes.chunks_exact(block).collect();
        let size = u32_at(bytes, 44)?;
        let map = u32_at(bytes, 52)?;
        let indices = *pages.get(map).context("MSF directory map")?;
        let mut used = BTreeSet::from([0, 1, 2]);
        ensure!(used.insert(map), "MSF block map overlap");
        let mut claim = |data: &[u8], i| -> Result<usize> {
            let page = u32_at(data, i)?;
            ensure!(page < pages.len() && used.insert(page), "invalid or reused MSF page");
            Ok(page)
        };
        let mut directory = Vec::new();
        for i in 0..size.div_ceil(block) {
            directory.extend_from_slice(pages[claim(indices, i * 4)?]);
        }
        directory.truncate(size);
        let count = u32_at(&directory, 0)?;
        let mut offset = 4 + 4 * count;
        ensure!(count <= 65535 && offset <= size, "MSF stream count");
        let mut streams = Vec::new();
        for i in 0..count {
            let length = u32_at(&directory, 4 + i * 4)?;
            let mut blocks = Vec::new();
            if length != u32::MAX as usize {
                for _ in 0..length.div_ceil(block) {
                    blocks.push(claim(&directory, offset)?);
                    offset += 4;
                }
            }
            streams.push((length, blocks));
        }
        ensure!(offset == size, "MSF directory size");
        Ok(Self { pages, streams })
    }

    fn get(&self, index: usize) -> Result<Vec<u8>> {
        let (size, blocks) = self.streams.get(index).context("missing PDB stream")?;
        ensure!(*size != u32::MAX as usize, "absent PDB stream");
        let mut result = Vec::with_capacity(*size);
        for &page in blocks {
            result.extend_from_slice(self.pages[page]);
        }
        result.truncate(*size);
        Ok(result)
    }
}

fn name<'a>(data: &'a [u8], offset: &mut usize) -> Result<&'a [u8]> {
    let s = data.get(*offset..).context("module name")?;
    let len = s.iter().position(|&b| b == 0).context("unterminated module name")?;
    *offset += len + 1;
    Ok(&s[..len])
}

// Windows canonicalization can add the verbatim prefix, while CodeView
// generally stores drive paths. Never open a path obtained from the image.
fn path_matches(record: &[u8], supplied: &str) -> Result<bool> {
    let expected = fs::canonicalize(supplied)?;
    #[cfg(windows)]
    {
        fn normalized(s: &str) -> String {
            s.strip_prefix(r"\\?\").unwrap_or(s).replace('/', "\\").to_ascii_lowercase()
        }
        Ok(normalized(str::from_utf8(record)?) == normalized(expected.to_str().context("non-Unicode path")?))
    }
    #[cfg(not(windows))]
    Ok(record == expected.as_os_str().as_encoded_bytes())
}

fn modules(data: &[u8], paths: &[Source]) -> Result<usize> {
    let mut offset = 0;
    let mut count = 0;
    while offset < data.len() {
        offset += 64;
        let module = name(data, &mut offset)?;
        let obj = name(data, &mut offset)?;
        if let Some(path) = paths.get(count) {
            let label = path.member.as_ref().map_or(obj, |name| name.as_bytes());
            ensure!(module == label && path_matches(obj, &path.path)?, "PDB module {count} identity");
        }
        count += 1;
        offset = offset.next_multiple_of(4);
    }
    ensure!(offset == data.len() && count > paths.len(), "PDB module extent");
    Ok(count)
}

fn substream<'a>(dbi: &'a [u8], offset: &mut usize, field: usize) -> Result<&'a [u8]> {
    let start = *offset;
    *offset += u32_at(dbi, field)?;
    dbi.get(start..*offset).context("DBI substream bounds")
}

pub struct Request<'a> {
    pub path: String,
    pub objects: Vec<Source>,
    pub raw: &'a [u8],
}

pub struct Debug {
    dbi: Vec<u8>,
    first: usize,
    last: usize,
    modules: usize,
    direct: usize,
}

impl Debug {
    pub fn read(image: &mut Image, raw: &[u8], path: &str, paths: &[Source]) -> Result<Self> {
        let (dir, len) = image.dirs[6];
        ensure!(len == 28 && image.read::<4>(dir + 12)? == 2, "expected one CodeView debug record");
        image.claim(".rdata", dir, len)?;
        let size = image.read::<4>(dir + 16)?;
        let rva = image.read::<4>(dir + 20)?;
        let file = image.read::<4>(dir + 24)?;
        image.claim(".rdata", rva, size)?;
        let rsds = image.bytes(rva, size)?;
        let headers = u32_at(raw, 60)? + 264;
        let records = &raw[headers..headers + 40 * image.sections.len()];
        ensure!(
            records.as_chunks::<40>().0.iter().any(|s| s.starts_with(b".rdata\0\0")
                && u32_at(s, 20).ok().is_some_and(|p| p + (rva - image.sections[".rdata"].start) == file)),
            "CodeView file offset"
        );
        let codeview = rsds.get(24..).and_then(|p| p.strip_suffix(&[0])).context("CodeView path extent")?;
        ensure!(rsds.starts_with(b"RSDS") && path_matches(codeview, path)?, "CodeView PDB path");
        let data = fs::read(path)?;
        let msf = Streams::parse(&data)?;
        let info = msf.get(1)?;
        let age = u32_at(rsds, 20)?;
        ensure!(age > 0 && age == u32_at(&info, 8)? && info.get(12..28) == rsds.get(4..20), "PDB GUID or age");
        let dbi = msf.get(3)?;
        ensure!(
            u32_at(&dbi, 0)? == 0xffffffff
                && u32_at(&dbi, 4)? == 19990903
                && u16_at(&dbi, 58)? == 0x8664
                && u32_at(&dbi, 8)? == age,
            "DBI header or age"
        );
        let mut at = 64;
        let modules = modules(substream(&dbi, &mut at, 24)?, paths)?;
        let first = at + 4;
        let sc = substream(&dbi, &mut at, 28)?;
        let last = at;
        ensure!(u32_at(sc, 0)? == 0xf12eba2d && (last - first).is_multiple_of(28), "DBI contribution records");
        let map = substream(&dbi, &mut at, 32)?;
        let n = image.sections.len() + 1;
        ensure!(map.len() == 4 + 20 * n && u16_at(map, 0)? == n && u16_at(map, 2)? == n, "DBI section count");
        for (i, item) in map[4..].as_chunks::<20>().0.iter().enumerate() {
            let size = if i == n - 1 { u32::MAX as usize } else { u32_at(records, 40 * i + 8)? };
            ensure!(
                u16_at(item, 6)? == i + 1 && u32_at(item, 12)? == 0 && u32_at(item, 16)? == size,
                "DBI section map"
            );
        }
        for field in [36, 40, 52] {
            substream(&dbi, &mut at, field)?;
        }
        let debug = substream(&dbi, &mut at, 48)?;
        ensure!(at == dbi.len() && msf.get(u16_at(debug, 10)?)? == records, "PDB section headers");
        Ok(Self { dbi, first, last, modules, direct: paths.len() })
    }

    pub fn ranges(&self, image: &Image, inputs: &Inputs<'_>, places: &BTreeMap<Id, usize>) -> Result<()> {
        let mut sections: Vec<_> = image.sections.values().collect();
        sections.sort_by_key(|s| s.start);
        let mut expected: BTreeSet<_> = inputs
            .parts
            .iter()
            .filter(|p| p.pooled.is_none())
            .map(|p| (p.id.0, places[&p.id], p.len, p.checksum))
            .collect();
        let mut pool = inputs.parts.iter().find(|p| p.pooled == Some(0)).map(|p| places[&p.id]);
        let mut previous = 0;
        for sc in self.dbi[self.first..self.last].as_chunks::<28>().0 {
            let segment = u16_at(sc, 0)?.checked_sub(1).context("DBI segment zero")?;
            let section = sections.get(segment).context("DBI segment")?;
            let offset = u32_at(sc, 4)?;
            let len = u32_at(sc, 8)?;
            let module = u16_at(sc, 16)?;
            ensure!(module < self.modules && offset + len <= section.bytes.len(), "DBI contribution range");
            if len == 0 {
                continue;
            }
            let address = section.start + offset;
            ensure!(address >= previous, "overlapping DBI contributions");
            previous = address + len;
            if pool == Some(address) {
                ensure!(
                    module + 1 == self.modules && len == inputs.pool_size && u32_at(sc, 20)? == 0,
                    "PDB string pool"
                );
                pool = None;
            } else if module < self.direct {
                ensure!(
                    expected.remove(&(module, address, len, u32_at(sc, 20)? as u32)),
                    "PDB contribution owner, range or CRC at {address:#x}"
                );
            }
        }
        ensure!(expected.is_empty() && pool.is_none(), "missing PDB contribution");
        Ok(())
    }
}
