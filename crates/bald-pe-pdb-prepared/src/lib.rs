#![forbid(unsafe_code)]

//! What a PDB needs of its objects that can be done before the image is
//! laid out, or as its modules are collected.

use anyhow::{Context as _, Result, ensure};
use bald_codeview_type_stream::Stream;
use bald_codeview_types::TypeSink;
use bald_pdb_model::{Module, ModuleStream, OutputBytes, OutputStream, TypeSource};
use bald_pdb_msf_file::place::Placer;
use bald_pdb_msf_file::prefix::Batch;
use bald_pdb_symbols::draft_module_stream;
use bald_pdb_type_merge::types;
use rayon::prelude::*;
use std::sync::Arc;
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

/// Type merging depends on input types and names, not output section addresses.
/// Retain the borrowed inputs so a later writer cannot accidentally apply these
/// maps to different modules or different CodeView storage.
pub struct PreparedTypes<'a> {
    sources: Vec<TypeSource<'a>>,
    type_server_dir: Option<std::path::PathBuf>,
    type_server_inputs: Vec<([u8; 16], std::path::PathBuf)>,
    ifcs: Option<&'a bald_pdb_type_server::ifc::Inputs>,
    merged: bald_codeview_types::Merged,
    /// The merged types' and IDs' streams, once they are placed: `merged`
    /// has the records no longer.
    streams: Option<Streams>,
    /// The blocks of the streams that `draft` built, if it placed those.
    placed: Option<Batch>,
}

/// The merged types' stream.
pub enum TypeStream {
    Memory(Arc<Stream>),
    /// Only the file has it, but for the bytes after its last whole block.
    File {
        count: usize,
        size: usize,
        rest: Vec<u8>,
    },
}

impl TypeStream {
    /// How many types, and how many bytes with the header.
    pub fn size(&self) -> (usize, usize) {
        match self {
            Self::Memory(stream) => (stream.records().len(), stream.bytes().len()),
            Self::File { count, size, .. } => (*count, *size),
        }
    }

    /// The bytes, if they are in memory.
    pub fn bytes(&self) -> &[u8] {
        match self {
            Self::Memory(stream) => stream.bytes(),
            Self::File { .. } => &[],
        }
    }

    /// The bytes after the first `head`, all the whole blocks'.
    pub fn after(&self, head: usize) -> Vec<u8> {
        match self {
            Self::Memory(stream) => stream.bytes()[head..].to_vec(),
            Self::File { rest, .. } => rest.clone(),
        }
    }
}

/// The types' and IDs' streams, first in a large PDB: they are ready before
/// the modules' are, which take most of the PDB's time.
pub struct Streams {
    pub types: TypeStream,
    pub ids: Arc<Stream>,
    /// Their blocks, and whether the file has them.
    pub batch: Batch,
    /// Their hash streams, if made already.
    pub hashes: Option<[Vec<u8>; 2]>,
}

impl Streams {
    /// Give the streams' hashes these streams: the first ones' `index`, the
    /// next the others'.
    pub fn number_hashes(&mut self, par: &bald_par::Par, index: u16, id_index: u16) {
        let types = match &mut self.types {
            TypeStream::Memory(types) => Some((types, index)),
            TypeStream::File { .. } => None,
        };
        for (stream, index) in types.into_iter().chain([(&mut self.ids, id_index)]) {
            // The file's writer may have it still: what it wrote is filled in.
            match Arc::get_mut(stream) {
                Some(stream) => stream.set_hash_stream(index),
                None => assert!(self.batch.is_copied(), "only the file's writer shares a type stream"),
            }
        }
        let words = [index, id_index].map(Stream::hash_stream_word);
        let in_file = words.map(|word| if self.batch.is_copied() { vec![word] } else { Vec::new() });
        self.batch.fill(par, &words.map(|(_, word)| vec![word]), in_file.into());
    }
}

/// How a link lays its PDB out.
#[derive(Clone, Copy)]
pub struct Layout {
    /// What the modules' objects have.
    pub input_bytes: usize,
    pub page_size: Option<u32>,
    pub guid_of_contents: bool,
}

impl Layout {
    /// About how large a PDB is whose types' and IDs' streams have `streams`
    /// bytes: Clang's, Godot's and Chromium's are a fifth to a third of
    /// their objects.
    fn expected_bytes(&self, streams: usize) -> usize {
        streams + self.input_bytes / 5
    }

    /// The first blocks of a large PDB, which its types' and IDs' streams of
    /// `sizes` take; none for a small one's.
    fn leading(&self, sizes: [usize; 2]) -> Result<Option<Batch>> {
        let expected = self.expected_bytes(sizes.iter().sum());
        if expected < PLACED_MIN {
            return Ok(None);
        }
        // Of another size only if the PDB outgrows this one's limits.
        let block_size = match self.page_size {
            Some(size) => size as usize,
            None => bald_pdb_msf_write::write::choose_block_size(&vec![1 << 30; expected.div_ceil(1 << 30)])?,
        };
        Batch::leading(&sizes, block_size, self.guid_of_contents).map(Some)
    }
}

/// Gives a merge's types to the PDB's file as they are made, and hashes them
/// while they are in the caches of who made them.
struct TypeWriter<'o> {
    out: &'o dyn OutputStream,
    layout: Layout,
    begun: bald_par::Once<Begun>,
}
struct Begun {
    batch: Batch,
    size: usize,
    /// Each type's value in the hash stream.
    values: Vec<AtomicU32>,
    digest: bald_par::Mutex<u128>,
    /// What comes after the last whole block, with where it is.
    rest: bald_par::Mutex<Vec<(usize, Vec<u8>)>>,
}

impl TypeSink for TypeWriter<'_> {
    fn begin(&self, sizes: [usize; 2], types: usize) -> Result<bool> {
        let Some(batch) = self.layout.leading(sizes)? else { return Ok(false) };
        let values = (0..types).map(|_| AtomicU32::new(0)).collect();
        let begun = Begun { batch, size: sizes[0], values, digest: Default::default(), rest: Default::default() };
        ensure!(self.begun.set(begun).is_ok(), "a PDB's types were merged twice");
        Ok(true)
    }

    fn take(&self, at: usize, first: usize, offsets: &[u32], bytes: Vec<u8>) -> Result<()> {
        let begun = self.begun.get().context("a PDB's types have no place")?;
        let ends = offsets[1..].iter().map(|&end| end as usize - at).chain([bytes.len()]);
        for ((&start, end), value) in offsets.iter().zip(ends).zip(&begun.values[first..]) {
            value.store(bald_codeview_type_stream::hash_value(&bytes[start as usize - at..end])?, Relaxed);
        }
        if begun.batch.is_hashed() {
            let digest = bald_codeview_type_stream::digest(first, offsets, &bytes);
            begun.digest.with(|sum| *sum = sum.wrapping_add(digest));
        }
        begun.write(at, bytes, self.out);
        Ok(())
    }
}

impl Begun {
    fn write(&self, at: usize, bytes: Vec<u8>, out: &dyn OutputStream) {
        let whole = self.batch.head(0).max(at);
        if at + bytes.len() > whole {
            self.rest.with(|rest| rest.push((whole, bytes[whole - at..].to_vec())));
        }
        let whole = 0..bytes.len();
        self.batch.stream_part(0, at, (OutputBytes::Owned(bytes), whole), out);
    }
}

/// Below this many bytes expected, a PDB is made whole before it is written.
const PLACED_MIN: usize = 128 << 20;
/// The hash stream of a type stream, until the PDB's modules are counted.
const UNKNOWN: u16 = u16::MAX;

impl PreparedTypes<'_> {
    /// The merged ID records.
    fn ids(&self) -> &bald_codeview_types::Records {
        self.streams.as_ref().map_or(&self.merged.ids, |streams| streams.ids.records())
    }

    /// Place the types' and IDs' streams first in a large PDB, give them to
    /// `out`, its file, if that takes any yet, and hash them. In a small PDB
    /// they have no place yet, and no `placer` places the modules'.
    fn write_streams(
        &mut self,
        par: &bald_par::Par,
        layout: Layout,
        out: Option<&dyn OutputStream>,
        begun: Option<Begun>,
    ) -> Result<()> {
        use bald_codeview_type_stream::{header, page_marks};
        let records = |records: &mut bald_codeview_types::Records| std::mem::take(records);
        let (types, mut batch, digest, type_hashes) = match begun {
            Some(begun) => {
                let out = out.context("a PDB's types have no file")?;
                let offsets = std::mem::take(&mut self.merged.types.offsets);
                let marks = page_marks(par, &offsets, begun.size, 0)?;
                let header = header(offsets.len(), begun.size, marks.len(), UNKNOWN)?;
                begun.write(0, header.to_vec(), out);
                let Begun { batch, size, values, digest, rest } = begun;
                let mut rest = rest.into_inner();
                rest.sort_unstable();
                let rest = rest.into_iter().flat_map(|(_, bytes)| bytes).collect();
                let values = par.chunks(&values, 1 << 16);
                let mut hashes: Vec<Vec<u8>> = values
                    .map(|run| run.iter().flat_map(|value| value.load(Relaxed).to_le_bytes()).collect())
                    .collect();
                hashes.push(marks);
                let hashes = bald_parallel_write::par_flatten(par, hashes);
                (TypeStream::File { count: offsets.len(), size, rest }, batch, digest.into_inner(), Some(hashes))
            }
            None => {
                let sizes = [&self.merged.types, &self.merged.ids].map(|records| records.bytes.len());
                let Some(batch) = layout.leading(sizes)? else { return Ok(()) };
                let types = Arc::new(Stream::new(par, records(&mut self.merged.types), UNKNOWN)?);
                if let Some(out) = out {
                    batch.stream(0, &(types.clone() as _), out);
                }
                let digest = if batch.is_hashed() { types.digest(par) } else { 0 };
                let hashes = types.hashes(par).ok();
                (TypeStream::Memory(types), batch, digest, hashes)
            }
        };
        let ids = Arc::new(Stream::new(par, records(&mut self.merged.ids), UNKNOWN)?);
        if let Some(out) = out {
            batch.stream(1, &(ids.clone() as _), out);
        }
        let mut digests = batch.digests_of(par, ids.bytes());
        if batch.is_hashed() {
            // The types' count and marks follow from their offsets, which
            // their records' lengths say.
            digests = digests.after(digest.to_le_bytes());
        }
        if out.is_some() {
            batch.copied(digests)
        } else {
            batch.digested(digests)
        }
        // An error comes again from the PDB's writer, which has no hashes then.
        let hashes = type_hashes.zip(ids.hashes(par).ok()).map(|(types, ids)| [types, ids]);
        self.streams = Some(Streams { types, ids, batch, hashes });
        Ok(())
    }

    /// Build all but the names of `module`'s stream, module `index` in the
    /// PDB, where no module imports types from another.
    /// With `placer`, the stream goes there, for `place` to hand over what
    /// is left of it in memory.
    pub fn draft(&self, par: &bald_par::Par, index: usize, module: &mut Module<'_>, placer: Option<&Placer<'_>>) {
        // Those lose their debug information.
        if !self.merged.unusable.iter().any(|&(unusable, _)| unusable == index) {
            let types = bald_pdb_symbols::ModuleTypes::new(&self.merged, index, &[]);
            let draft = draft_module_stream(par, module, types, self.ids()).and_then(|mut draft| {
                let ModuleStream { bytes, symbols_size, globals, scan, .. } = &mut draft.stream;
                *scan = Some(bald_pdb_symbol_indexes::scan(bytes, *symbols_size, globals)?);
                Ok(draft)
            });
            module.draft = Some(draft);
            module.release_draft_inputs();
        }
        if let Some(placer) = placer {
            let bytes = match &mut module.draft {
                Some(Ok(draft)) => std::mem::take(&mut draft.stream.bytes),
                _ => Vec::new(),
            };
            // The stream ends with an empty list of global references.
            placer.submit(index, bytes, 4);
        }
    }

    /// Where `draft` puts the streams of `modules` modules, after those that
    /// the types', for `out`, the file, if it takes any yet; `None` where
    /// those have no place.
    pub fn placer<'o>(&self, modules: usize, out: Option<&'o dyn OutputStream>) -> Option<Placer<'o>> {
        self.streams.as_ref().map(|streams| Placer::after(&streams.batch, modules, out))
    }

    /// The merged types, their streams and the blocks of the modules', for a PDB
    /// of `modules`, which must be what they were prepared from.
    pub fn for_inputs(
        self,
        modules: &[Module<'_>],
        type_server_dir: Option<&std::path::Path>,
        type_server_inputs: &[([u8; 16], std::path::PathBuf)],
        ifcs: Option<&bald_pdb_type_server::ifc::Inputs>,
    ) -> Result<(bald_codeview_types::Merged, Option<Streams>, Option<Batch>)> {
        ensure!(
            self.type_server_dir.as_deref() == type_server_dir
                && self.type_server_inputs == type_server_inputs
                && self.ifcs.map(std::ptr::from_ref) == ifcs.map(std::ptr::from_ref)
                && self.sources.len() == modules.len()
                && self.sources.iter().zip(modules.iter()).all(|(source, module)| {
                    source.name == module.name
                        && source.types.len() == module.types.len()
                        && std::ptr::eq(source.types.as_ptr(), module.types.as_ptr())
                }),
            "prepared PDB types do not match the module inputs"
        );
        Ok((self.merged, self.streams, self.placed))
    }

    /// How much of the PDB's file to prepare ahead of its modules: all of it,
    /// about, where too much does no harm (`bald_output_early_map`), and
    /// otherwise what there is so far.
    pub fn bytes_ahead(&self, layout: Layout) -> usize {
        let types = self.streams.as_ref().map_or(self.merged.types.bytes.len(), |streams| streams.types.size().1);
        let streams = types + self.ids().bytes.len();
        if cfg!(windows) { streams } else { layout.expected_bytes(streams) }
    }

    /// Take over the streams of `modules`, all of which `draft` gave a placer
    /// that ended with these.
    pub fn place(&mut self, (batch, streams): (Batch, Vec<Vec<u8>>), modules: &mut [Module<'_>]) -> Result<()> {
        ensure!(streams.len() == modules.len(), "PDB module streams do not match the modules");
        for (index, (module, stream)) in modules.iter_mut().zip(streams).enumerate() {
            if let Some(Ok(draft)) = &mut module.draft {
                draft.stream.bytes = stream;
                draft.head = if batch.is_copied() { batch.head(index) } else { 0 };
            }
        }
        self.placed = Some(batch);
        Ok(())
    }
}

/// How a PDB that takes streams while it is made is laid out, and its file, if
/// that takes any yet.
pub type Streamed<'o> = (Layout, Option<&'o dyn OutputStream>);

/// Merge the types of `sources`. With `streamed`, a large PDB's streams of them
/// are placed, and given to its file.
pub fn prepare_types_with_servers<'a>(
    par: &bald_par::Par,
    sources: &[TypeSource<'a>],
    type_server_dir: Option<&std::path::Path>,
    inputs: &[([u8; 16], std::path::PathBuf)],
    ifcs: Option<&'a bald_pdb_type_server::ifc::Inputs>,
    ready: &bald_pdb_type_facts::ahead::Ready,
    streamed: Option<Streamed<'_>>,
) -> Result<PreparedTypes<'a>> {
    let writer =
        streamed.and_then(|(layout, out)| Some(TypeWriter { out: out?, layout, begun: bald_par::Once::new() }));
    let sink = writer.as_ref().map(|writer| writer as &dyn TypeSink);
    let merged =
        types::merge_sources_with_ifc_timed(par, sources, type_server_dir, inputs, ifcs, ready, sink, &mut |_| {})?;
    let mut prepared = PreparedTypes {
        merged,
        ifcs,
        type_server_inputs: inputs.to_vec(),
        sources: sources.to_vec(),
        type_server_dir: type_server_dir.map(std::path::Path::to_owned),
        streams: None,
        placed: None,
    };
    if let Some((layout, out)) = streamed {
        prepared.write_streams(par, layout, out, writer.and_then(|writer| writer.begun.into_inner()))?;
    }
    Ok(prepared)
}
