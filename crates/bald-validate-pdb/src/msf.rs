//! The streams of an MSF 7 file.
use anyhow::{Context, Result, ensure};
use std::collections::BTreeSet;

pub fn word<const N: usize>(bytes: &[u8], at: usize) -> Result<usize> {
    let mut value = [0; 8];
    value[..N].copy_from_slice(bytes.get(at..at + N).context("truncated field")?);
    Ok(usize::try_from(u64::from_le_bytes(value))?)
}

pub struct Streams<'a> {
    pages: Vec<&'a [u8]>,
    streams: Vec<(usize, Vec<usize>)>,
}

impl<'a> Streams<'a> {
    pub fn parse(bytes: &'a [u8]) -> Result<Self> {
        ensure!(bytes.starts_with(b"Microsoft C/C++ MSF 7.00\r\n\x1aDS\0\0\0"), "MSF signature");
        let block = word::<4>(bytes, 32)?;
        ensure!(
            block == 4096 && bytes.len() == block * word::<4>(bytes, 40)? && bytes.len() <= 512 << 20,
            "MSF extent"
        );
        let pages: Vec<_> = bytes.chunks_exact(block).collect();
        let size = word::<4>(bytes, 44)?;
        let map = word::<4>(bytes, 52)?;
        let indices = *pages.get(map).context("MSF directory map")?;
        let mut used = BTreeSet::from([0, 1, 2]);
        ensure!(used.insert(map), "MSF block map overlap");
        let mut claim = |data: &[u8], i| -> Result<usize> {
            let page = word::<4>(data, i)?;
            ensure!(page < pages.len() && used.insert(page), "invalid or reused MSF page");
            Ok(page)
        };
        let mut directory = Vec::new();
        for i in 0..size.div_ceil(block) {
            directory.extend_from_slice(pages[claim(indices, i * 4)?]);
        }
        directory.truncate(size);
        let count = word::<4>(&directory, 0)?;
        let mut offset = 4 + 4 * count;
        ensure!(count <= 65535 && offset <= size, "MSF stream count");
        let mut streams = Vec::new();
        for i in 0..count {
            let length = word::<4>(&directory, 4 + i * 4)?;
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

    pub fn get(&self, index: usize) -> Result<Vec<u8>> {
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
