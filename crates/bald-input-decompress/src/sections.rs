//! Optional content/geometry overrides. Ordinary inputs allocate no map.
use anyhow::{Context, Result};
use bald_elf_abi::Shdr;
use bald_elf_types::{SHF_ALLOC, SHF_COMPRESSED, SHT_NULL, SHT_PROGBITS};
use bald_input_storage::LinkStorage;
use bald_par::ParIteratorExt as _;
use rayon::prelude::*;
use rustc_hash::FxHashMap;
use std::sync::Arc;

#[derive(Debug)]
struct Deferred<'a> {
    stream: crate::Stream<'a>,
    decoded: bald_par::Once<Result<Vec<u8>, String>>,
}

#[derive(Clone, Debug)]
enum Contents<'a> {
    Ready(&'a [u8]),
    // CTF and STABS edits clone the override map. Share the decoded
    // buffer, including a failed decode, across those views of the input.
    Deferred(Arc<Deferred<'a>>),
}

impl<'a> Contents<'a> {
    fn deferred(stream: crate::Stream<'a>) -> Self {
        Self::Deferred(Arc::new(Deferred { stream, decoded: bald_par::Once::new() }))
    }
}

#[derive(Clone, Debug, Default)]
pub struct Overrides<'link>(FxHashMap<u32, (Contents<'link>, u64)>);

impl<'link> Overrides<'link> {
    pub fn retain(self, storage: &'link LinkStorage) -> &'link Self {
        // SAFETY: dropping the map does not read its borrowed section contents.
        storage.with_arena(|arena| &*unsafe { arena.boxed_borrowed(self) })
    }

    pub fn insert(&mut self, index: u32, (bytes, align): (&'link [u8], u64)) {
        self.0.insert(index, (Contents::Ready(bytes), align));
    }

    fn set(&mut self, (index, value): Rewritten<'link>) {
        self.0.insert(index, value);
    }

    fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn contains_key(&self, index: &u32) -> bool {
        self.0.contains_key(index)
    }

    pub fn geometry(&self, index: u32) -> Option<(u64, u64)> {
        let (contents, align) = self.0.get(&index)?;
        let size = match contents {
            Contents::Ready(bytes) => bytes.len() as u64,
            Contents::Deferred(data) => data.stream.size,
        };
        Some((size, (*align).max(1)))
    }

    /// Keep diagnostic order independent of the hash map and worker scheduling.
    pub fn deferred_sections(&self) -> Vec<u32> {
        let pending =
            |c: &Contents| matches!(c, Contents::Deferred(data) if !data.decoded.get().is_some_and(Result::is_ok));
        let mut sections: Vec<_> = self.0.iter().filter(|(_, (c, _))| pending(c)).map(|(&index, _)| index).collect();
        sections.sort_unstable();
        sections
    }

    pub fn bytes(&self, index: u32) -> Option<Result<&[u8]>> {
        let (contents, _) = self.0.get(&index)?;
        Some(match contents {
            Contents::Ready(bytes) => Ok(*bytes),
            Contents::Deferred(data) => data
                .decoded
                .get_or_init(|| data.stream.decode().map_err(|e| e.to_string()))
                .as_deref()
                .map_err(|e| bald_error::implementation::message(e.clone())),
        })
    }
}

/// Whether a section always stays as the file has it: the program reads a loaded one, whatever its name.
fn kept(flags: u64) -> bool {
    flags & (SHF_ALLOC | SHF_COMPRESSED) == SHF_ALLOC
}

#[derive(Clone, Copy)]
pub struct Inputs<'a, 'link> {
    pub data: &'link [u8],
    pub headers: &'a [Shdr],
    pub names: &'a [u8],
    pub elf32: bool,
    pub lld: bool,
    pub has_rewrites: bool,
}

pub fn parse<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    name: &str,
    inputs: Inputs<'_, 'link>,
) -> Result<Option<&'link Overrides<'link>>> {
    parse_for_link(par, storage, name, inputs, false)
}

/// Eager objects reach the driver's validation barrier. Lazy members
/// and objects introduced afterwards must finish decoding here.
pub fn parse_for_link<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    name: &str,
    inputs: Inputs<'_, 'link>,
    expansion: bool,
) -> Result<Option<&'link Overrides<'link>>> {
    if !inputs.has_rewrites {
        return Ok(None);
    }
    let overlap = expansion && inputs.data.len() >= 128 << 20 && storage.overlap_debug() && workers() >= 4;
    let rewriter = Rewriter { storage, name, defer_debug: storage.defer_debug(), overlap, inputs };
    let mut sections = Overrides::default();
    rewriter.rewrite_all(par, &mut sections)?;
    if sections.is_empty() {
        return Ok(None);
    }
    Ok(Some(sections.retain(storage)))
}

fn workers() -> usize {
    rayon::current_num_threads()
}

/// The index of a section, its new contents and their alignment.
type Rewritten<'link> = (u32, (Contents<'link>, u64));

/// What the sections of an object have in common.
#[derive(Clone, Copy)]
struct Rewriter<'a, 'link> {
    storage: &'link LinkStorage,
    name: &'a str,
    inputs: Inputs<'a, 'link>,
    defer_debug: bool,
    overlap: bool,
}

impl<'link> Rewriter<'_, 'link> {
    fn undecoded(self, index: usize) -> String {
        let tail = self.inputs.names.get(self.inputs.headers[index].sh_name as usize..).unwrap_or_default();
        let section = tail.split(|byte| *byte == 0).next().unwrap_or_default();
        format!("{}: cannot decompress section {}", self.name, String::from_utf8_lossy(section))
    }

    fn rewrite_all(self, par: &bald_par::Par, sections: &mut Overrides<'link>) -> Result<()> {
        let headers = self.inputs.headers;
        let groups = if self.inputs.data.len() >= 2 * 1024 * 1024 && workers() > 1 {
            stream_groups(headers)
        } else {
            Vec::new()
        };
        if !groups.is_empty() {
            return self.rewrite_groups(par, groups, sections);
        }
        for index in 0..headers.len() {
            self.accept(sections, self.rewrite(par, index))?;
        }
        Ok(())
    }

    /// The section if it is compressed or has stabs. The others stay as the file has them.
    #[inline(always)]
    fn rewrite(self, par: &bald_par::Par, index: usize) -> Result<Option<Rewritten<'link>>> {
        let Inputs { data, headers, names, .. } = self.inputs;
        let header = &headers[index];
        // A null section has no contents, and its offset and size need not lie in the file.
        if header.sh_type == SHT_NULL || kept(header.sh_flags) {
            return Ok(None);
        }
        let tail = names.get(header.sh_name as usize..).unwrap_or_default();
        // As in bfd, a legacy .zdebug section is compressed only when it
        // starts with its "ZLIB" header; an empty or raw one stays as it is.
        let legacy = header.sh_flags & SHF_ALLOC == 0
            && tail.starts_with(b".zdebug_")
            && crate::section_data(data, headers, index, self.name)?.starts_with(b"ZLIB");
        if header.sh_flags & SHF_COMPRESSED != 0 || legacy {
            let raw = crate::section_data(data, headers, index, self.name)?;
            let restored = self.restore(par, raw, header, tail, legacy).with_context(|| self.undecoded(index))?;
            return Ok(Some((index as u32, restored)));
        }
        // HdrSym counts records and bytes in each object's string table.
        // Preserve those bases by concatenating records without alignment gaps.
        let alignment = if tail.starts_with(b".stabstr\0") {
            1
        } else if tail.starts_with(b".stab\0") {
            4
        } else {
            return Ok(None);
        };
        let raw = crate::section_data(data, headers, index, self.name)?;
        Ok(Some((index as u32, (Contents::Ready(raw), alignment))))
    }

    /// Decompress a section, or keep its stream for later.
    fn restore(
        self,
        par: &bald_par::Par,
        raw: &'link [u8],
        header: &Shdr,
        tail: &[u8],
        legacy: bool,
    ) -> Result<(Contents<'link>, u64)> {
        let (stream, align) = crate::compressed_stream(raw, header, legacy, self.inputs.elf32, self.inputs.lld)?;
        // Stripped data is needed only for diagnostics. Large single
        // streams in retained debug can run beside layout, which must
        // validate them even when a script discards their sections.
        let pending = self.overlap
            && stream.can_overlap_layout()
            && (8 << 20..=512 << 20).contains(&stream.size)
            && header.sh_flags & SHF_COMPRESSED != 0
            && tail.starts_with(b".debug_");
        if (self.defer_debug || pending)
            && header.sh_type == SHT_PROGBITS
            && header.sh_flags & SHF_ALLOC == 0
            && (tail.starts_with(b".debug") || tail.starts_with(b".zdebug_"))
        {
            stream.check_size()?;
            return Ok((Contents::deferred(stream), align));
        }
        Ok((Contents::Ready(self.storage.retain(stream.decode_eager(par)?)), align))
    }

    /// Rewrite the groups in parallel.
    fn rewrite_groups(
        self,
        par: &bald_par::Par,
        groups: Vec<std::ops::Range<usize>>,
        sections: &mut Overrides<'link>,
    ) -> Result<()> {
        let results: Vec<_> =
            par.into_iter(groups).with_max_len(1).map_par(|par, group| self.rewrite_group(par, group)).collect();
        // Keep the first error in section order, as in the serial path.
        for group in results {
            for result in group {
                self.accept(sections, result)?;
            }
        }
        Ok(())
    }

    /// What `rewrite` gives for these sections, except for those that stay as the file has them.
    fn rewrite_group(
        self,
        par: &bald_par::Par,
        group: std::ops::Range<usize>,
    ) -> Vec<Result<Option<Rewritten<'link>>>> {
        let mut results = Vec::new();
        for index in group {
            let result = self.rewrite(par, index);
            if !matches!(result, Ok(None)) {
                results.push(result);
            }
        }
        results
    }

    #[inline(always)]
    fn accept(self, sections: &mut Overrides<'link>, result: Result<Option<Rewritten<'link>>>) -> Result<()> {
        if self.overlap && result.is_err() {
            self.check_deferred(sections)?;
        }
        if let Some(section) = result? {
            sections.set(section);
        }
        Ok(())
    }

    /// A later eager failure must not mask a malformed earlier stream.
    fn check_deferred(self, sections: &Overrides<'link>) -> Result<()> {
        for index in sections.deferred_sections() {
            if let Some(bytes) = sections.bytes(index) {
                bytes.with_context(|| self.undecoded(index as usize))?;
            }
        }
        Ok(())
    }
}

// A partial link can put all the large compressed sections next to one
// another at the end of the header table. Splitting by header count can
// then leave one worker decoding every stream. Start a new group at each
// large stream after the first, keeping all other headers in input order.
// A single stream needs no extra work or allocation.
fn stream_groups(headers: &[Shdr]) -> Vec<std::ops::Range<usize>> {
    let mut groups = Vec::new();
    let mut start = 0;
    let mut first = true;
    for (index, header) in headers.iter().enumerate() {
        if header.sh_flags & SHF_COMPRESSED == 0 || header.sh_size < 256 * 1024 {
            continue;
        }
        if !first {
            groups.push(start..index);
            start = index;
        }
        first = false;
    }
    if start != 0 {
        groups.push(start..headers.len());
    }
    groups
}

#[cfg(test)]
mod tests {
    use super::{Contents, Inputs, LinkStorage, SHF_COMPRESSED, SHT_NULL, Shdr, parse};
    use bald_elf_types::{ELFCOMPRESS_ZLIB, SHF_ALLOC, SHT_PROGBITS};

    #[test]
    fn stripped_debug_geometry_is_lazy_and_reads_are_shared() {
        let payload = vec![0x42; 256];
        let mut bytes = Vec::from(u64::from(ELFCOMPRESS_ZLIB).to_le_bytes());
        bytes.extend_from_slice(&(payload.len() as u64).to_le_bytes());
        bytes.extend_from_slice(&16u64.to_le_bytes());
        bytes.extend(miniz_oxide::deflate::compress_to_vec_zlib(&payload, 6));
        let header = Shdr {
            sh_name: 0,
            sh_type: SHT_PROGBITS,
            sh_flags: SHF_COMPRESSED,
            sh_offset: 0,
            sh_size: bytes.len() as u64,
            sh_addralign: 8,
            sh_addr: 0,
            sh_link: 0,
            sh_info: 0,
            sh_entsize: 0,
        };
        let null = Shdr { sh_name: 19, sh_type: SHT_NULL, sh_flags: 0, sh_offset: u64::MAX, ..header };
        let headers =
            [header, Shdr { sh_flags: SHF_COMPRESSED | SHF_ALLOC, ..header }, Shdr { sh_name: 12, ..header }, null];
        let pool = rayon::ThreadPoolBuilder::new().num_threads(2).build().unwrap();
        bald_test_support_par::install(&pool, |par| {
            let storage = LinkStorage::new();
            storage.set_section_policy(false, true);
            let inputs = Inputs {
                data: &bytes,
                headers: &headers,
                names: b".debug_info\0.other\0.stab\0",
                elf32: false,
                lld: false,
                has_rewrites: true,
            };
            let sections = parse(par, &storage, "lazy.o", inputs).unwrap().unwrap();
            assert_eq!(sections.geometry(0), Some((256, 16)));
            assert_eq!(sections.geometry(3), None);
            let Contents::Deferred(data) = &sections.0[&0].0 else { panic!("unexpected eager decode") };
            assert!(data.decoded.get().is_none());
            for index in [1, 2] {
                assert!(matches!(sections.0[&index].0, Contents::Ready(_)));
            }
            let edited = sections.clone();
            let (a, b) = par.join(|_| sections.bytes(0).unwrap().unwrap(), |_| edited.bytes(0).unwrap().unwrap());
            assert_eq!(a, payload);
            assert!(std::ptr::eq(a, b));
            assert!(data.decoded.get().is_some());
        });
    }

    #[test]
    fn large_streams_preserve_section_indices_alignments_and_first_error() {
        let mut bytes = Vec::new();
        let mut headers = Vec::new();
        let names = b".debug_info\0.debug_str\0";
        for (name, value, alignment) in [(0, 0x31, 8u64), (12, 0x72, 1)] {
            let data = vec![value; 1024 * 1024];
            let offset = bytes.len();
            bytes.extend_from_slice(&u64::from(ELFCOMPRESS_ZLIB).to_le_bytes());
            bytes.extend_from_slice(&(data.len() as u64).to_le_bytes());
            bytes.extend_from_slice(&alignment.to_le_bytes());
            bytes.extend(miniz_oxide::deflate::compress_to_vec_zlib(&data, 0));
            headers.push(Shdr {
                sh_name: name,
                sh_type: SHT_PROGBITS,
                sh_flags: SHF_COMPRESSED,
                sh_offset: offset as u64,
                sh_size: (bytes.len() - offset) as u64,
                sh_addralign: 8,
                sh_addr: 0,
                sh_link: 0,
                sh_info: 0,
                sh_entsize: 0,
            });
        }
        let large = headers[0];
        let small = Shdr { sh_size: 256 * 1024 - 1, ..large };
        let plain = Shdr { sh_flags: 0, ..large };
        assert!(super::stream_groups(&[small, plain, large]).is_empty());
        assert_eq!(super::stream_groups(&[plain, large, small, large, large, plain]), [0..3, 3..4, 4..6]);
        let pool = rayon::ThreadPoolBuilder::new().num_threads(2).build().unwrap();
        bald_test_support_par::install(&pool, |par| {
            let storage = LinkStorage::new();
            let inputs =
                || Inputs { data: &bytes, headers: &headers, names, elf32: false, lld: false, has_rewrites: true };
            let sections = parse(par, &storage, "large.o", inputs()).unwrap().unwrap();
            assert_eq!(sections.0.len(), 2);
            for (index, value, alignment) in [(0, 0x31, 8), (1, 0x72, 1)] {
                let data = sections.bytes(index).unwrap().unwrap();
                assert_eq!(sections.geometry(index), Some((1024 * 1024, alignment)));
                assert_eq!(data.len(), 1024 * 1024);
                assert!(data.iter().all(|&b| b == value));
            }
            let mut bad = headers.clone();
            for header in &mut bad {
                header.sh_size -= 4;
            }
            let err = parse(par, &storage, "bad.o", Inputs { headers: &bad, ..inputs() }).unwrap_err();
            assert_eq!(err.to_string(), "bad.o: cannot decompress section .debug_info");
        });
    }
}
