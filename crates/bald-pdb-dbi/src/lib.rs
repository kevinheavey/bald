//! The DBI stream: module records, section contributions and map, source
//! files, the EC name table and the optional debug streams.

use anyhow::{Context, Result, ensure};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_error::implementation::integer_context as int_context;
use bald_par::Par;
use bald_pdb_model::{pad4, push16};
use bald_pdb_source_names::{Names, SourceId};
use rayon::prelude::*;

/// lld-link's first contribution of a module that has none of its own (the
/// linker module, or an import library's `<dll>` one): no section, size -1,
/// module -1.
pub const NO_CONTRIBUTION: [u8; 28] =
    [0xff, 0xff, 0, 0, 0, 0, 0, 0, 0xff, 0xff, 0xff, 0xff, 0, 0, 0, 0, 0xff, 0xff, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];

/// A present DBI module stream cannot have the on-disk nil index.
/// Invert the bits so the nil value is the niche for Option<ModuleStream>.
#[derive(Clone, Copy)]
pub struct ModuleStreamIndex(std::num::NonZeroU16);
impl ModuleStreamIndex {
    pub fn new(index: u16) -> Result<Self> {
        Self::checked(index).context("nil DBI module stream index")
    }
    fn checked(index: u16) -> Option<Self> {
        std::num::NonZeroU16::new(!index).map(Self)
    }
    pub fn get(self) -> u16 {
        !self.0.get()
    }
}

pub struct ModuleStream {
    pub index: ModuleStreamIndex,
    pub symbols_size: u32,
    pub c13_size: u32,
}
/// Four consecutive streams for globals, publics, symbol records and section headers.
#[derive(Clone, Copy)]
pub struct IndexStreams(u16);
impl IndexStreams {
    pub fn new(first: u16) -> Result<Self> {
        anyhow::ensure!(first < u16::MAX - 3, "DBI stream indexes reach the nil stream");
        Ok(Self(first))
    }
    pub fn globals(self) -> u16 {
        self.0
    }
    pub fn publics(self) -> u16 {
        self.0 + 1
    }
    pub fn records(self) -> u16 {
        self.0 + 2
    }
    pub fn headers(self) -> u16 {
        self.0 + 3
    }
}
pub struct DbiModule<'a> {
    pub module_name: &'a str,
    pub obj_name: &'a str,
    /// Its stream, or none (an import library's `<dll>` module).
    pub stream: Option<ModuleStream>,
    pub sources: &'a [String],
    /// Its first section contribution's record; zeros when `None`.
    pub first: Option<[u8; 28]>,
    /// Its PDB file's EC name: 1, the linker module's PDB path, or 0.
    pub ec_name: u32,
}

#[derive(Clone, Copy)]
pub struct DbiExtra<'a> {
    pub indexes: IndexStreams,
    pub section_contributions: &'a [u8],
    pub section_map: &'a [u8],
    /// The PDB path the linker module names in the EC table.
    pub linker_pdb: Option<&'a str>,
    /// The New FPO and FPO streams, for an image with x86 frame data.
    pub new_fpo: Option<u16>,
    pub old_fpo: Option<u16>,
}

pub fn dbi_stream(par: &Par, machine: u16, modules: &[DbiModule<'_>], extra: &DbiExtra<'_>) -> Result<Vec<u8>> {
    write_dbi(machine, modules, extra, Full(par), |out, bytes| {
        bald_parallel_write::append_bytes(par, out, bytes);
    })
}

/// [`dbi_stream`] of modules whose source files are those of `names` that
/// `lists` have for each, not `DbiModule::sources`.
pub fn dbi_stream_of_ids(
    par: &Par,
    machine: u16,
    modules: &[DbiModule<'_>],
    extra: &DbiExtra<'_>,
    (names, lists): (&Names, &[&[SourceId]]),
) -> Result<Vec<u8>> {
    write_dbi(machine, modules, extra, ByIds(par, names, lists), |out, bytes| {
        bald_parallel_write::append_bytes(par, out, bytes);
    })
}

/// Keep module names and contributions while omitting their private streams.
pub fn stripped_dbi_stream(machine: u16, modules: &[DbiModule<'_>], extra: &DbiExtra<'_>) -> Result<Vec<u8>> {
    write_dbi(machine, modules, extra, Stripped, |out, bytes| out.extend_from_slice(bytes))
}

trait Recipe {
    const STRIPPED: bool;
    /// The link's parallelism, but for a stripped PDB's.
    fn par(&self) -> Option<&Par> {
        None
    }
    /// How many source files module `index` has.
    fn sources(&self, _index: usize, module: &DbiModule<'_>) -> usize {
        module.sources.len()
    }
    fn file_info(self, modules: &[DbiModule<'_>]) -> Result<Vec<u8>>;
}
struct Full<'a>(&'a Par);
/// The modules' source files by their IDs.
struct ByIds<'a>(&'a Par, &'a Names, &'a [&'a [SourceId]]);
struct Stripped;

impl Recipe for Full<'_> {
    const STRIPPED: bool = false;
    fn par(&self) -> Option<&Par> {
        Some(self.0)
    }
    fn file_info(self, modules: &[DbiModule<'_>]) -> Result<Vec<u8>> {
        build_file_info(self.0, modules)
    }
}

impl Recipe for ByIds<'_> {
    const STRIPPED: bool = false;
    fn par(&self) -> Option<&Par> {
        Some(self.0)
    }
    fn sources(&self, index: usize, _module: &DbiModule<'_>) -> usize {
        self.2[index].len()
    }
    fn file_info(self, modules: &[DbiModule<'_>]) -> Result<Vec<u8>> {
        let Self(par, names, lists) = self;
        ensure!(modules.len() == lists.len(), "PDB source files do not match the modules");
        let (mut out, offsets_at) = file_info_offsets(lists.iter().map(|list| list.len()))?;
        let names_at = out.len();
        let uses = names.first_uses(par, lists);
        // Each block of the names in parallel, with where each name is in it.
        type Block = (Vec<u8>, Vec<(SourceId, usize)>);
        let blocks: Vec<Block> = (par.chunks(&uses, 1024))
            .map(|uses| {
                let (mut bytes, mut at) = (Vec::new(), Vec::with_capacity(uses.len()));
                for &(_, _, id) in uses {
                    at.push((id, bytes.len()));
                    bytes.extend_from_slice(&bald_input_file_name::restore(names.get(id).as_bytes()));
                    bytes.push(0);
                }
                (bytes, at)
            })
            .collect();
        let mut offsets = Vec::with_capacity(uses.len());
        for (bytes, at) in blocks {
            let base = out.len() - names_at;
            for (id, at) in at {
                let offset = u32::try_from(base + at).map_err(|e| int_context(e, "PDB source names exceed 4 GiB"))?;
                offsets.push((id, offset));
            }
            out.extend_from_slice(&bytes);
        }
        let unique = offsets.len();
        let offsets = names.table(0, offsets);
        let mut rest = &mut out[offsets_at..names_at];
        let slots: Vec<&mut [u8]> =
            lists.iter().map(|list| rest.split_off_mut(..4 * list.len()).expect("the table has every file")).collect();
        par.into_iter(slots).zip(lists).for_each(|(slots, list)| {
            for (slot, &id) in slots.as_chunks_mut::<4>().0.iter_mut().zip(*list) {
                *slot = offsets.get(id).to_le_bytes();
            }
        });
        Le::put_at::<u16>(&mut out, 2, unique.min(u16::MAX as usize) as u16);
        pad4(&mut out);
        Ok(out)
    }
}

impl Recipe for Stripped {
    const STRIPPED: bool = true;
    fn file_info(self, modules: &[DbiModule<'_>]) -> Result<Vec<u8>> {
        let mut info = file_info_header(modules.len())?;
        info.resize(4 + 4 * modules.len(), 0);
        Ok(info)
    }
}

fn write_module_stream(record: &mut [u8; 64], stream: Option<&ModuleStream>, stripped: bool) {
    let stream = if stripped { None } else { stream };
    Le::put_at::<u16>(record, 34, stream.map_or(u16::MAX, |s| s.index.get()));
    Le::put_at::<u32>(record, 36, stream.map_or(0, |s| s.symbols_size));
    Le::put_at::<u32>(record, 44, stream.map_or(0, |s| s.c13_size));
}

// Build one complete header independently of the output prefix. The module
// loop only appends, so no field offset can address an earlier record.
fn module_header(
    first: Option<&[u8; 28]>,
    stream: Option<&ModuleStream>,
    sources: usize,
    ec_name: u32,
    stripped: bool,
) -> Result<[u8; 64], std::num::TryFromIntError> {
    let mut record = [0; 64];
    if let Some(first) = first {
        record[4..32].copy_from_slice(first);
    }
    write_module_stream(&mut record, stream, stripped);
    if !stripped {
        Le::put_at::<u16>(&mut record, 48, u16::try_from(sources)?);
        Le::put_at::<u32>(&mut record, 60, ec_name);
    }
    Ok(record)
}

fn write_dbi<R: Recipe>(
    machine: u16,
    modules: &[DbiModule<'_>],
    extra: &DbiExtra<'_>,
    recipe: R,
    append: impl Fn(&mut Vec<u8>, &[u8]),
) -> Result<Vec<u8>> {
    let sources: Vec<usize> = modules.iter().enumerate().map(|(index, module)| recipe.sources(index, module)).collect();
    let record = |index: usize, module: &DbiModule<'_>, out: &mut Vec<u8>| -> Result<()> {
        let header =
            module_header(module.first.as_ref(), module.stream.as_ref(), sources[index], module.ec_name, R::STRIPPED)
                .map_err(|e| int_context(e, "too many source files in one PDB module"))?;
        out.extend_from_slice(&header);
        for name in [&module.module_name, &module.obj_name] {
            // An archive member's name may hold a NUL, which ends it here.
            let name = bald_input_file_name::restore(name.as_bytes());
            out.extend(name.iter().take_while(|&&byte| byte != 0));
            out.push(0);
        }
        // Every record starts at a multiple of 4.
        pad4(out);
        Ok(())
    };
    let mut out = vec![0u8; 64];
    match recipe.par() {
        Some(par) => {
            const BLOCK: usize = 256;
            let blocks: Vec<Vec<u8>> = (par.chunks(modules, BLOCK).enumerate())
                .map(|(block, modules)| {
                    let mut out = Vec::new();
                    for (at, module) in modules.iter().enumerate() {
                        record(block * BLOCK + at, module, &mut out)?;
                    }
                    Ok(out)
                })
                .collect::<Result<_>>()?;
            blocks.iter().for_each(|block| out.extend_from_slice(block));
        }
        None => {
            for (index, module) in modules.iter().enumerate() {
                record(index, module, &mut out)?;
            }
        }
    }

    let file_info = recipe.file_info(modules)?;
    let modules_size = out.len() - 64;
    Le::put_at::<u32>(&mut out, 0, u32::MAX); // version signature
    Le::put_at::<u32>(&mut out, 4, 19_990_903); // V70 DBI
    Le::put_at::<u32>(&mut out, 8, 1); // age
    Le::put_at::<u16>(&mut out, 12, extra.indexes.globals()); // globals stream
    // Build 14.11 in the new version format (the high bit), as lld-link
    // writes it.
    Le::put_at::<u16>(&mut out, 14, 0x8e0b);
    Le::put_at::<u16>(&mut out, 16, extra.indexes.publics()); // publics stream
    Le::put_at::<u16>(&mut out, 20, extra.indexes.records()); // symbol-record stream
    Le::put_at::<u32>(
        &mut out,
        24,
        u32::try_from(modules_size).map_err(|e| int_context(e, "PDB module table is too large"))?,
    );
    Le::put_at::<u32>(
        &mut out,
        36,
        u32::try_from(file_info.len()).map_err(|e| int_context(e, "PDB file table is too large"))?,
    );
    Le::put_at::<u32>(&mut out, 28, u32::try_from(extra.section_contributions.len())?);
    Le::put_at::<u32>(&mut out, 32, u32::try_from(extra.section_map.len())?);
    Le::put_at::<u32>(&mut out, 48, 22); // eleven optional-debug stream indices
    // The EC name table (module NIs address it): the PDB path for the
    // linker module, else empty.
    let ec_names = extra.linker_pdb.map_or_else(
        || vec![0xfe, 0xef, 0xfe, 0xef, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        bald_pdb_linker::ec_names,
    );
    Le::put_at::<u32>(
        &mut out,
        52,
        u32::try_from(ec_names.len()).map_err(|e| int_context(e, "PDB EC name table is too large"))?,
    );
    if R::STRIPPED {
        Le::put_at::<u16>(&mut out, 56, 2); // DBI IsStripped
    }
    Le::put_at::<u16>(&mut out, 58, machine);
    out.reserve(extra.section_contributions.len() + extra.section_map.len() + file_info.len() + ec_names.len() + 22);
    append(&mut out, extra.section_contributions);
    out.extend_from_slice(extra.section_map);
    append(&mut out, &file_info);
    out.extend_from_slice(&ec_names);
    for i in 0..11 {
        push16(
            &mut out,
            match i {
                5 if !extra.section_map.is_empty() => extra.indexes.headers(),
                0 => extra.old_fpo.unwrap_or(u16::MAX),
                9 => extra.new_fpo.unwrap_or(u16::MAX),
                _ => u16::MAX,
            },
        );
    }
    Ok(out)
}

/// Where each of the input contributions `inputs` keeps its data CRC in
/// the DBI stream `dbi`, as bytes from the stream's end, for patches that
/// rewrite it in place: its record in the contribution substream, whose
/// records `order` lists by index in the contributions (the inputs first),
/// and, for a module's first contribution, the copy in the module's
/// record; 0 where there is none.
pub fn crc_positions(dbi: &[u8], order: &[u32], inputs: &[bald_pdb_model::Contribution]) -> Result<Vec<[u32; 2]>> {
    checksum_offsets(dbi, order, inputs).map_err(anyhow::Error::msg)
}

#[inline(always)]
fn checksum_offsets(
    dbi: &[u8],
    order: &[u32],
    inputs: &[bald_pdb_model::Contribution],
) -> Result<Vec<[u32; 2]>, &'static str> {
    let at32 = |at: usize| -> Result<usize, &'static str> {
        let bytes = dbi.get(at..at + 4).ok_or("truncated DBI stream")?;
        Ok(u32::from_le_bytes(bytes.try_into().unwrap()) as usize)
    };
    let module_end = 64 + at32(24)?;
    // Every position is from the end, so a length that fits does for all.
    u32::try_from(dbi.len()).map_err(|_| "a DBI stream of 4 GiB or more")?;
    let mut out = vec![[0; 2]; inputs.len()];
    for (k, &i) in order.iter().enumerate() {
        if let Some(slot) = out.get_mut(i as usize) {
            slot[0] = (dbi.len() - (module_end + 4 + 28 * k + 20)) as u32;
        }
    }
    // Each module record's start, then its first input contribution's.
    let mut records = Vec::new();
    let mut at = 64;
    while at + 64 <= module_end {
        records.push(at);
        let name = string_end(dbi, at + 64)?;
        at = (string_end(dbi, name)? + 3) & !3;
    }
    let mut seen = vec![false; records.len()];
    for (slot, c) in out.iter_mut().zip(inputs) {
        let module = usize::from(c.module);
        if let Some(first) = seen.get_mut(module).filter(|seen| !**seen) {
            *first = true;
            slot[1] = (dbi.len() - (records[module] + 4 + 20)) as u32;
        }
    }
    Ok(out)
}

/// The offset just past the NUL that ends the string at `at`.
fn string_end(bytes: &[u8], at: usize) -> Result<usize, &'static str> {
    let tail = bytes.get(at..).ok_or("truncated DBI module record")?;
    let nul = tail.iter().position(|&b| b == 0).ok_or("unterminated DBI module name")?;
    Ok(at + nul + 1)
}

fn file_info_header(module_count: usize) -> Result<Vec<u8>> {
    let mut out = Vec::new();
    push16(&mut out, u16::try_from(module_count).map_err(|e| int_context(e, "PDB module count exceeds u16"))?);
    // NumSourceFiles is a legacy, saturated count of unique names. Readers
    // derive the actual offset-array length from the per-module file counts.
    push16(&mut out, 0);
    for index in 0..module_count {
        push16(&mut out, u16::try_from(index).map_err(|e| int_context(e, "PDB module index exceeds u16"))?);
    }
    Ok(out)
}

/// The file info up to its table of name offsets, zeros so far, for modules
/// with `counts` source files; and where that table starts.
fn file_info_offsets(counts: impl ExactSizeIterator<Item = usize> + Clone) -> Result<(Vec<u8>, usize)> {
    let total = counts
        .clone()
        .try_fold(0usize, |total, count| total.checked_add(count).context("PDB source-file count overflows usize"))?;
    let mut out = file_info_header(counts.len())?;
    for count in counts {
        push16(&mut out, u16::try_from(count).map_err(|e| int_context(e, "PDB module source-file count exceeds u16"))?);
    }
    let offsets_at = out.len();
    let offsets_size = total.checked_mul(4).context("PDB source-file offset table overflows usize")?;
    let offsets_end = offsets_at.checked_add(offsets_size).context("PDB source-file offset table overflows usize")?;
    out.resize(offsets_end, 0);
    Ok((out, offsets_at))
}

#[inline(never)]
fn build_file_info(par: &Par, modules: &[DbiModule<'_>]) -> Result<Vec<u8>> {
    let (mut out, offsets_at) = file_info_offsets(modules.iter().map(|module| module.sources.len()))?;
    // Every module's sources in order, hashed in parallel, their first
    // occurrences found in parallel too (serially, 135 ms of Chromium's).
    fn hashed(source: &String) -> (u64, &[u8]) {
        let mut hasher = rustc_hash::FxHasher::default();
        std::hash::Hash::hash(source.as_bytes(), &mut hasher);
        (std::hash::Hasher::finish(&hasher), source.as_bytes())
    }
    let candidates: Vec<(u64, &[u8])> =
        par.iter(modules).flat_map_iter(|module| module.sources.iter().map(hashed)).collect();
    append_names(par, &mut out, offsets_at, &candidates)
        .map_err(|e| int_context(e, "PDB source names exceed 4 GiB"))?;
    Ok(out)
}

#[inline(always)]
fn append_names(
    par: &Par,
    out: &mut Vec<u8>,
    offsets_at: usize,
    candidates: &[(u64, &[u8])],
) -> Result<(), std::num::TryFromIntError> {
    let first = bald_pdb_index::index::first_occurrences(par, candidates);
    // Each duplicate refers to an earlier row, so its offset is already
    // in the output table. Append unique strings directly after that table.
    let names_at = out.len();
    let mut unique = 0usize;
    let mut offsets = vec![0u32; candidates.len()];
    for (index, &(_, source)) in candidates.iter().enumerate().filter(|&(index, _)| first[index] as usize == index) {
        unique += 1;
        offsets[index] = u32::try_from(out.len() - names_at)?;
        out.extend_from_slice(&bald_input_file_name::restore(source));
        out.push(0);
    }
    // Most sources are another module's too: a large link names millions.
    (par.chunks_mut(&mut out[offsets_at..names_at], 4).zip(&first)).with_min_len(4096).for_each(|(slot, &owner)| {
        slot.copy_from_slice(&offsets[owner as usize].to_le_bytes());
    });
    Le::put_at::<u16>(out, 2, unique.min(u16::MAX as usize) as u16);
    pad4(out);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shared_offsets_survive_empty_modules_and_new_names() {
        let files = [vec!["ab".to_owned(), "c".to_owned()], vec![], vec!["d".to_owned(), "c".to_owned()]];
        let modules = files.each_ref().map(|sources| DbiModule {
            module_name: "m.obj",
            obj_name: "m.obj",
            stream: None,
            sources,
            first: None,
            ec_name: 0,
        });
        let table = bald_test_support_par::par(|par| Full(par).file_info(&modules)).unwrap();
        let stripped = Stripped.file_info(&modules).unwrap();
        assert_eq!(stripped.len(), 16);
        assert_eq!(Le::get_at::<u16>(&stripped, 0), 3);
        assert!(stripped[10..].iter().all(|&byte| byte == 0));
        assert_eq!([0, 2, 10, 12, 14].map(|at| Le::get_at::<u16>(&table, at)), [3, 3, 2, 0, 2]);
        assert_eq!([16, 20, 24, 28].map(|at| Le::get_at::<u32>(&table, at)), [0, 3, 5, 3]);
        assert_eq!(&table[32..], b"ab\0c\0d\0\0");
    }

    #[test]
    fn source_file_table_supports_more_than_u16_total_references() {
        let sources: Vec<String> = (0..40_000).map(|n| format!("{n}.h")).collect();
        let modules: Vec<_> = (0..2)
            .map(|_| DbiModule {
                module_name: "m.obj",
                obj_name: "m.obj",
                stream: None,
                sources: &sources,
                first: None,
                ec_name: 0,
            })
            .collect();
        let table = bald_test_support_par::par(|par| Full(par).file_info(&modules)).unwrap();
        let read16 = |at| Le::get_at::<u16>(&table, at);
        assert_eq!(read16(0), 2);
        assert_eq!(read16(2), 40_000);
        assert_eq!((read16(4), read16(6)), (0, 1));
        assert_eq!((read16(8), read16(10)), (40_000, 40_000));
        let names_at = 12 + 80_000 * 4;
        for i in 0..40_000 {
            let at = 12 + i * 4;
            let offset = Le::get_at::<u32>(&table, at) as usize;
            assert_eq!(&table[at..at + 4], &table[at + 160_000..at + 160_004]);
            assert!(table[names_at + offset..].starts_with(format!("{i}.h\0").as_bytes()));
        }
    }
}

#[test]
fn index_streams_reserve_nil() {
    assert_eq!(IndexStreams::new(u16::MAX - 4).unwrap().headers(), u16::MAX - 1);
    assert!(IndexStreams::new(u16::MAX - 3).is_err());
}

#[test]
fn present_modules_exclude_the_nil_index() {
    for index in 0..u16::MAX {
        assert_eq!(ModuleStreamIndex::new(index).unwrap().get(), index);
    }
    assert!(ModuleStreamIndex::new(u16::MAX).is_err());
    assert_eq!(std::mem::size_of::<Option<ModuleStream>>(), std::mem::size_of::<ModuleStream>());
}
