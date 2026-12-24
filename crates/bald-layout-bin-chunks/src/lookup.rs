use crate::{Chunk, Chunks};
use bald_arithmetic::Pow2Alignment;
use bald_elf_types::{SHF_TLS, SHT_NOTE};
use bald_layout_bin_names::FoldedSection;
use bald_layout_bin_script::ContribRank;
use rustc_hash::FxHashMap;
type ChunkKey<'link> = (&'link [u8], u64);

#[inline]
fn rank_key(rank: ContribRank, sh_type: u32, flags: u64, lld: bool) -> u64 {
    let class =
        if lld { u8::from(sh_type == SHT_NOTE) } else { bald_layout_section_init::compatibility(flags, sh_type) };
    rank.spec().map_or(0, |spec| u64::from(spec.get()) + 1) | (u64::from(class) << 32)
}

type Hashed<'link> = FxHashMap<ChunkKey<'link>, usize>;

/// Map the names of the first `count` chunks. Aeneas has no loop that keeps a
/// map with borrowed keys; the few chunks at which a file switches to a map
/// suit a recursion.
fn remember<'link>(mut hashed: Hashed<'link>, chunks: &[Chunk<'link>], count: usize, lld: bool) -> Hashed<'link> {
    if count == 0 {
        return hashed;
    }
    let index = count - 1;
    let chunk = &chunks[index];
    if !chunk.continued {
        hashed.insert((chunk.name, rank_key(chunk.rank, chunk.sh_type, chunk.first_flags, lld)), index);
    }
    remember(hashed, chunks, index, lld)
}

/// Names from one table are often the same slice, which needs no comparison.
#[inline(always)]
fn same_name(a: &[u8], b: &[u8]) -> bool {
    std::ptr::eq(a, b) || a == b
}

/// What an input section asks of its file's chunks.
#[derive(Clone, Copy)]
pub struct Input<'link> {
    pub section: FoldedSection<'link>,
    pub rank: ContribRank,
    pub flags: u64,
    /// The flags that its chunk collects ([`Chunk::wx`]).
    pub wx: u64,
    pub align: Pow2Alignment,
    /// Its size, or its slot in an incremental link.
    pub advance: u64,
}

/// Why a file's chunks cannot take a section.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Refused {
    /// The chunk with this index and the section differ in `SHF_TLS`.
    Tls(usize),
    Overflow(&'static str),
}

const HASHED_NAME_LOOKUP_THRESHOLD: usize = 32;
#[derive(Default)]
pub struct ChunkLookup<'link> {
    lld: bool,
    default_script: bool,
    hashed: Option<Hashed<'link>>,
}

impl<'link> ChunkLookup<'link> {
    #[inline(always)]
    pub fn new(lld: bool, default_script: bool) -> Self {
        Self { lld, default_script: default_script && !lld, hashed: None }
    }
    #[inline(always)]
    pub fn lld(&self) -> bool {
        self.lld
    }
    /// Lay a section out in the chunk of its output name: the chunk's index and
    /// the offset there. The first section of a name adds a chunk, and one that
    /// is stricter than its run starts another.
    #[inline(always)]
    pub fn place(
        &mut self,
        chunks: &mut Chunks<'link>,
        input: Input<'link>,
        sections_seen: usize,
        total_sections: usize,
    ) -> Result<(usize, u64), Refused> {
        let Input { section, rank, flags, wx, align, advance } = input;
        let Some(first) = self.first_run(chunks, section, rank, flags) else {
            // Offset zero satisfies every alignment. Seed the chunk once.
            let index = chunks.push(Chunk::first(section, rank, flags, wx, advance, align));
            self.inserted(chunks, index, sections_seen, total_sections);
            return Ok((index, 0));
        };
        let index = chunks.run_for(first, align);
        let chunk = &mut chunks.as_mut_slice()[index];
        // The first contributor already supplied these bits for this file.
        if chunk.first_flags != flags {
            if (chunk.first_flags ^ flags) & SHF_TLS != 0 {
                return Err(Refused::Tls(index));
            }
            chunk.wx |= wx;
        }
        self.merge_type(chunk, section);
        match chunk.reserve(align, advance) {
            Ok(start) => Ok((index, start)),
            Err(reason) => Err(Refused::Overflow(reason)),
        }
    }

    /// Accumulate the section type just as successive output lookups would.
    /// ```compile_fail,E0308
    /// fn add(chunk: &mut bald_layout_bin_chunks::Chunk<'_>) {
    ///     let lookup = bald_layout_bin_chunks::lookup::ChunkLookup::new(true, false);
    ///     lookup.merge_type(chunk, bald_elf_types::SHT_PROGBITS);
    /// }
    /// ```
    #[inline]
    pub fn merge_type(&self, chunk: &mut Chunk<'_>, section: bald_layout_bin_names::FoldedSection<'_>) {
        let output = &mut chunk.sh_type;
        let (_, input) = section.parts();
        if *output != input {
            if self.lld {
                *output = bald_elf_types::SHT_PROGBITS;
            } else if *output == bald_elf_types::SHT_NOBITS {
                *output = input;
            }
        }
    }

    /// The first run of the output name that takes this section.
    #[inline(always)]
    fn first_run(
        &mut self,
        chunks: &Chunks<'link>,
        section: FoldedSection<'link>,
        rank: ContribRank,
        flags: u64,
    ) -> Option<usize> {
        let found = self.find(chunks, section, rank, flags);
        if found.is_some() { found } else { self.find_default(chunks, section, rank, flags) }
    }

    #[inline(always)]
    pub fn find(
        &self,
        chunks: &Chunks<'link>,
        section: bald_layout_bin_names::FoldedSection<'link>,
        rank: ContribRank,
        flags: u64,
    ) -> Option<usize> {
        let (name, sh_type) = section.parts();
        if let Some(hashed) = &self.hashed {
            return hashed.get(&(name, rank_key(rank, sh_type, flags, self.lld))).copied();
        }
        self.first_match(chunks.as_slice(), name, sh_type, rank, flags)
    }

    #[inline(always)]
    fn first_match(
        &self,
        chunks: &[Chunk<'link>],
        name: &[u8],
        sh_type: u32,
        rank: ContribRank,
        flags: u64,
    ) -> Option<usize> {
        chunks.iter().position(|chunk| {
            same_name(chunk.name, name)
                && !chunk.continued
                && chunk.rank == rank
                && if self.lld {
                    (chunk.sh_type == SHT_NOTE) == (sh_type == SHT_NOTE)
                } else {
                    bald_layout_section_init::compatible(chunk.first_flags, chunk.sh_type, flags, sh_type)
                }
        })
    }
    #[cold]
    #[inline(never)]
    pub fn find_default(
        &mut self,
        chunks: &Chunks<'link>,
        section: bald_layout_bin_names::FoldedSection<'link>,
        rank: ContribRank,
        flags: u64,
    ) -> Option<usize> {
        let (name, sh_type) = section.parts();
        if !self.default_script || !bald_layout_section_init::default_statement(name) {
            return None;
        }
        let index = chunks.as_slice().iter().position(|chunk| chunk.name == name && chunk.rank == rank)?;
        if let Some(hashed) = &mut self.hashed {
            // Keep each encountered compatibility key as an alias to this
            // statement's chunk. Ordinary hits retain the original hot path.
            hashed.insert((name, rank_key(rank, sh_type, flags, self.lld)), index);
        }
        Some(index)
    }

    #[inline(always)]
    pub fn inserted(&mut self, chunks: &Chunks<'link>, index: usize, sections_seen: usize, total_sections: usize) {
        if let Some(hashed) = &mut self.hashed {
            let chunk = &chunks.as_slice()[index];
            hashed.insert((chunk.name, rank_key(chunk.rank, chunk.sh_type, chunk.first_flags, self.lld)), index);
        } else if total_sections >= HASHED_NAME_LOOKUP_THRESHOLD
            && chunks.as_slice().len() >= HASHED_NAME_LOOKUP_THRESHOLD
        {
            let capacity = if sections_seen <= HASHED_NAME_LOOKUP_THRESHOLD * 2 {
                total_sections.clamp(HASHED_NAME_LOOKUP_THRESHOLD, 16_384)
            } else {
                HASHED_NAME_LOOKUP_THRESHOLD
            };
            self.promote(chunks, capacity);
        }
    }

    #[cold]
    #[inline(never)]
    fn promote(&mut self, chunks: &Chunks<'link>, capacity: usize) {
        let hashed = FxHashMap::with_capacity_and_hasher(capacity, Default::default());
        let chunks = chunks.as_slice();
        self.hashed = Some(remember(hashed, chunks, chunks.len(), self.lld));
    }
}
