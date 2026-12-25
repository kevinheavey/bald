//! Canonical output names of SHF_MERGE inputs, shared by the dedup routes.
pub mod kept;

use anyhow::Result;
use rayon::prelude::*;
use rustc_hash::FxHashMap;

use bald_elf_types::SHF_ALLOC;
use bald_input_storage::LinkStorage;
use bald_input_types::{FileRef, InputSectionId};
use bald_layout_bin_merge_core::MergeInputId;
use bald_layout_bin_names::{OrphanNaming, decompressed_debug_name, output_name};

/// Index of one canonical output name within an SHF_MERGE dedup pass.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct MergeNameId(u32);

impl MergeNameId {
    #[inline(always)]
    pub const fn from_usize_unchecked(value: usize) -> Self {
        debug_assert!(value <= u32::MAX as usize);
        Self(value as u32)
    }

    #[inline]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

const _: [(); std::mem::size_of::<u32>()] = [(); std::mem::size_of::<MergeNameId>()];

/// A name group's cold header identity; MBIND uses the tuple's former padding.
#[derive(Clone, Copy)]
pub struct MergeMetadata {
    pub flags: u64,
    pub kind: u32,
    /// Zero for ordinary groups, otherwise node+1 and permission identity.
    pub mbind: u32,
}
const _: [(); 16] = [(); std::mem::size_of::<MergeMetadata>()];

/// Merge inputs per chunk of the parallel header pass.
const NAME_CHUNK: usize = 1024;

/// One canonical output name as one chunk of merge inputs first saw it.
struct NameStats<'link> {
    name: &'link [u8],
    /// First-seen (sh_flags, sh_type) — what get_sec creation saw.
    meta: MergeMetadata,
    align: u64,
    /// Fragments and bytes of whole-section representatives.
    frags: usize,
    bytes: u64,
    /// Some contributing section is SHF_ALLOC, so section GC may filter it.
    alloc: bool,
}

#[inline]
pub fn same_name(a: &[u8], b: &[u8]) -> bool {
    std::ptr::eq(a, b) || a == b
}

/// Names a search compares one by one before it builds an index. A final
/// link has a dozen; a partial link keeps the inputs' own names, one for
/// each function with strings when they were split into sections.
const LINEAR: usize = 16;

/// Finds a name group by its MBIND identity and content.
#[derive(Default)]
struct NameIndex<'link>(FxHashMap<(u32, &'link [u8]), usize>);

impl<'link> NameIndex<'link> {
    /// The position of a group among `len` (`group` gives each one's
    /// identity and name), or `len` when the caller must append it.
    #[inline]
    fn find(
        &mut self,
        len: usize,
        group: impl Fn(usize) -> (u32, &'link [u8]),
        (mbind, name): (u32, &'link [u8]),
    ) -> usize {
        if let Some(found) = (0..len.min(LINEAR)).find(|&i| {
            let known = group(i);
            known.0 == mbind && same_name(known.1, name)
        }) {
            return found;
        }
        if len < LINEAR { len } else { *self.0.entry((mbind, name)).or_insert(len) }
    }
}

/// What the names need of a merge input, and its bytes.
struct Header<'link> {
    name: &'link [u8],
    meta: MergeMetadata,
    align: u64,
    size: u64,
    data: &'link [u8],
}

/// The output name of a merge input. `mbind` says that it is a GNU MBIND section.
/// Inputs that share a fragment table must agree on it, since the table's
/// offsets are in one output section.
#[inline(always)]
pub fn name_of<'link>(
    storage: &'link LinkStorage,
    obj: FileRef<'link>,
    index: usize,
    naming: OrphanNaming,
    mbind: bool,
) -> &'link [u8] {
    let shdr = &obj.sections[index];
    // output_name yields canonical constants for almost every
    // merge section, so the pointer fast path resolves repeats;
    // the content compare keeps two spellings of one name in one
    // group (the dedup below MUST group exactly as get_sec's
    // by-content map will).
    // A legacy `.zdebug_*` section was decompressed at parse
    // and is named `.debug_*`, as the placement pass names it.
    let raw_name = obj.section_name(shdr);
    if naming.relocatable {
        decompressed_debug_name(storage, obj, index, raw_name).unwrap_or(raw_name)
    } else if mbind {
        bald_layout_mbind::output_name(shdr.sh_flags, shdr.sh_type)
    } else {
        match decompressed_debug_name(storage, obj, index, raw_name) {
            Some(name) => output_name(name),
            None if matches!(raw_name.get(1), Some(b's' | b'g')) => {
                bald_layout_bin_names::scripted_orphan_name(obj, raw_name, shdr, naming)
            }
            None => output_name(raw_name),
        }
    }
}

fn read_header<'link>(
    storage: &'link LinkStorage,
    files: &[FileRef<'link>],
    section: InputSectionId,
    naming: OrphanNaming,
) -> Result<Header<'link>> {
    let obj = files[section.file().index()];
    let index = section.section().index();
    let shdr = &obj.sections[index];
    let mbind = !naming.lld && shdr.sh_flags & bald_layout_mbind::FLAG != 0;
    let identity = if mbind {
        anyhow::ensure!(shdr.sh_flags & SHF_ALLOC != 0 && shdr.sh_info <= 4096, "invalid GNU MBIND merge section");
        (shdr.sh_info + 1) | ((shdr.sh_flags as u32 & 0x405) << 16)
    } else {
        0
    };
    let name = name_of(storage, obj, index, naming, mbind);
    let meta = MergeMetadata { flags: shdr.sh_flags, kind: shdr.sh_type, mbind: identity };
    // A compressed section counts with the bytes that are merged, not with those in the file.
    let (size, align) = obj.section_geometry(index);
    Ok(Header { name, meta, align, size, data: obj.section_bytes(index)? })
}

/// The names of one chunk of merge inputs.
#[derive(Default)]
struct ChunkNames<'link> {
    stats: Vec<NameStats<'link>>,
    index_of: NameIndex<'link>,
}

impl<'link> ChunkNames<'link> {
    /// Add an input, and return the number of its name. `own` counts the fragments of a representative.
    #[inline]
    fn add(&mut self, header: Header<'link>, own: Option<usize>) -> usize {
        let local = self.index_of.find(
            self.stats.len(),
            |i| (self.stats[i].meta.mbind, self.stats[i].name),
            (header.meta.mbind, header.name),
        );
        if local == self.stats.len() {
            self.stats.push(NameStats {
                name: header.name,
                meta: header.meta,
                align: 1,
                frags: 0,
                bytes: 0,
                alloc: false,
            });
        }
        let name = &mut self.stats[local];
        name.meta.flags |= header.meta.flags;
        name.align = name.align.max(header.align);
        name.alloc |= header.meta.flags & SHF_ALLOC != 0;
        if let Some(fragments) = own {
            name.frags += fragments;
            name.bytes += header.size;
        }
        local
    }
}

/// Aeneas rejects this assignment in a loop that can return early.
#[inline]
fn store<'link>(slots: &mut [&'link [u8]], slot: usize, value: &'link [u8]) {
    slots[slot] = value;
}

/// What a chunk of the header pass reads.
#[derive(Clone, Copy)]
struct NameInputs<'a, 'link> {
    storage: &'link LinkStorage,
    files: &'a [FileRef<'link>],
    merge_inputs: &'a [InputSectionId],
    naming: OrphanNaming,
    representatives: &'a [MergeInputId],
    fragments: &'a [usize],
}

impl<'link> NameInputs<'_, 'link> {
    /// Read the merge inputs from `first` on, one for each slot.
    fn read_chunk(
        self,
        first: usize,
        aligns: &mut [u64],
        data: &mut [&'link [u8]],
        locals: &mut [u32],
        found: &mut ChunkNames<'link>,
    ) -> Result<()> {
        for k in 0..aligns.len() {
            let si = first + k;
            let header = read_header(self.storage, self.files, self.merge_inputs[si], self.naming)?;
            let own = if self.representatives[si].index() == si { Some(self.fragments[si]) } else { None };
            aligns[k] = header.align;
            store(data, k, header.data);
            locals[k] = found.add(header, own) as u32;
        }
        Ok(())
    }

    /// Read all merge inputs in chunks.
    fn read_all(
        self,
        par: &bald_par::Par,
        aligns: &mut [u64],
        data: &mut [&'link [u8]],
        locals: &mut [u32],
    ) -> Result<Vec<Vec<NameStats<'link>>>> {
        par.chunks_mut(aligns, NAME_CHUNK)
            .zip(par.chunks_mut(data, NAME_CHUNK))
            .zip(par.chunks_mut(locals, NAME_CHUNK))
            .enumerate()
            .map(|(chunk, ((aligns, data), locals))| {
                let mut found = ChunkNames::default();
                self.read_chunk(chunk * NAME_CHUNK, aligns, data, locals, &mut found)?;
                Ok(found.stats)
            })
            .collect()
    }
}

/// The names of all chunks, in the order in which the inputs bring them.
#[derive(Default)]
struct NameGroups<'link> {
    names: Vec<&'link [u8]>,
    name_meta: Vec<MergeMetadata>,
    name_align: Vec<u64>,
    representative_frags_by_name: Vec<usize>,
    name_alloc: Vec<bool>,
    representative_bytes: u64,
    index_of: NameIndex<'link>,
}

impl<'link> NameGroups<'link> {
    /// Add what one chunk found about a name, and return the number of the name.
    #[inline]
    fn add(&mut self, stat: NameStats<'link>) -> MergeNameId {
        let ni = self.index_of.find(
            self.names.len(),
            |i| (self.name_meta[i].mbind, self.names[i]),
            (stat.meta.mbind, stat.name),
        );
        if ni == self.names.len() {
            self.names.push(stat.name);
            self.name_meta.push(stat.meta);
            self.name_align.push(1);
            self.representative_frags_by_name.push(0);
            self.name_alloc.push(false);
        }
        self.name_align[ni] = self.name_align[ni].max(stat.align);
        self.name_meta[ni].flags |= stat.meta.flags;
        self.representative_frags_by_name[ni] += stat.frags;
        self.name_alloc[ni] |= stat.alloc;
        self.representative_bytes += stat.bytes;
        MergeNameId::from_usize_unchecked(ni)
    }

    fn add_chunk(&mut self, stats: Vec<NameStats<'link>>) -> Vec<MergeNameId> {
        let mut numbers = Vec::with_capacity(stats.len());
        for stat in stats {
            numbers.push(self.add(stat));
        }
        numbers
    }
}

/// The names of the whole link, and the number of each chunk's names among them.
fn join_chunks(chunks: Vec<Vec<NameStats<'_>>>) -> (NameGroups<'_>, Vec<Vec<MergeNameId>>) {
    let mut groups = NameGroups::default();
    let mut remap = Vec::with_capacity(chunks.len());
    for stats in chunks {
        remap.push(groups.add_chunk(stats));
    }
    (groups, remap)
}

/// Every merge input's canonical output name, alignment and bytes, and per
/// name its first-seen metadata, alignment, representative fragment count
/// and whether any contributor is allocated. `fragments` counts those
/// that each whole-section representative scanned.
pub struct MergeNames<'link> {
    pub sec_align: Vec<u64>,
    pub merge_data: Vec<&'link [u8]>,
    pub names: Vec<&'link [u8]>,
    pub name_meta: Vec<MergeMetadata>,
    pub name_align: Vec<u64>,
    pub representative_frags_by_name: Vec<usize>,
    pub name_alloc: Vec<bool>,
    pub representative_bytes: u64,
    pub sec_ni: Vec<MergeNameId>,
}

pub fn merge_names<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    files: &[FileRef<'link>],
    merge_inputs: &[InputSectionId],
    naming: OrphanNaming,
    representatives: &[MergeInputId],
    fragments: &[usize],
) -> Result<MergeNames<'link>> {
    let nsec = merge_inputs.len();
    let inputs = NameInputs { storage, files, merge_inputs, naming, representatives, fragments };
    // Each section's header, name and bytes are cold: read them in parallel
    // Each chunk interns
    // its names locally; merging the chunks' short lists in order then
    // interns them in first-occurrence order without a serial walk over
    // every section.
    let mut sec_align = vec![0u64; nsec];
    let mut merge_data: Vec<&'link [u8]> = vec![&[]; nsec];
    let mut sec_local = vec![0u32; nsec];
    let chunk_names = inputs.read_all(par, &mut sec_align, &mut merge_data, &mut sec_local)?;
    let (groups, remap) = join_chunks(chunk_names);
    let sec_ni: Vec<MergeNameId> =
        par.iter(&sec_local).enumerate().map(|(si, &local)| remap[si / NAME_CHUNK][local as usize]).collect();
    let NameGroups {
        names, name_meta, name_align, representative_frags_by_name, name_alloc, representative_bytes, ..
    } = groups;
    Ok(MergeNames {
        sec_align,
        merge_data,
        names,
        name_meta,
        name_align,
        representative_frags_by_name,
        name_alloc,
        representative_bytes,
        sec_ni,
    })
}
