use anyhow::Result;
use bald_binary_read::endian::{ByteOrder, Le};
use bald_error::implementation::integer_context as int_context;
use bald_pdb_source_names::SourceId;
pub mod injected;
pub mod names;
pub mod scope;
#[derive(Clone)]
pub struct PublicSymbol<'a> {
    pub name: &'a [u8],
    pub section: u16,
    pub offset: u32,
    pub function: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Contribution {
    /// Zero-based DBI module index (unlike the one-based S_PROCREF module).
    pub module: u16,
    pub section: u16,
    pub offset: u32,
    pub size: u32,
    pub characteristics: u32,
    /// lld-link's CRC of an input section's bytes ([`data_crc`]); 0 for
    /// the linker's own chunks.
    pub data_crc: u32,
}

/// A section's index in its object, its contribution's data CRC, and where
/// the DBI stream keeps that, as bytes from its end (0 for none): a link
/// records millions for its patches.
pub type SectionCrc = (u32, u32, [u32; 2]);

/// lld-link's `DataCrc` of an input section of the object `file` whose
/// header gives `pointer_to_raw_data` and `size_of_raw_data`: LLVM's
/// `JamCRC` from 0 (zlib's CRC-32, starting from 0 and with no final
/// inversion) of the section's raw bytes, before relocation. An LLVM built
/// with zlib, as release builds are, computes 0xFFFFFFFF for a section
/// with no raw data pointer (uninitialized data): zlib's `crc32` answers 0
/// for a null buffer.
pub fn data_crc(file: &[u8], pointer_to_raw_data: u32, size_of_raw_data: u32) -> u32 {
    if pointer_to_raw_data == 0 {
        return u32::MAX;
    }
    let start = pointer_to_raw_data as usize;
    let raw = start.checked_add(size_of_raw_data as usize).and_then(|end| file.get(start..end)).unwrap_or_default();
    let mut hasher = crc32fast::Hasher::new_with_initial(u32::MAX);
    hasher.update(raw);
    !hasher.finalize()
}

/// PDB hashBufV8: reflected CRC-32 with zero initial state and no final xor.
#[inline]
pub fn record_crc(bytes: &[u8]) -> u32 {
    // Keep short records below the dispatcher setup cost.
    if bytes.len() > 20 {
        return injected::source_crc(bytes);
    }
    const TABLE: [u32; 256] = {
        let mut table = [0; 256];
        let mut i = 0;
        while i < 256 {
            let mut value = i as u32;
            let mut bit = 0;
            while bit < 8 {
                value = (value >> 1) ^ (0xedb8_8320 & 0u32.wrapping_sub(value & 1));
                bit += 1;
            }
            table[i] = value;
            i += 1;
        }
        table
    };
    bytes.iter().fold(0, |crc, &byte| (crc >> 8) ^ TABLE[((crc ^ u32::from(byte)) & 255) as usize])
}

/// lld-link's `S_COFFGROUP`: the span its input sections of one name and
/// characteristics cover in an output section.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoffGroup {
    pub name: Vec<u8>,
    pub section: u16,
    pub offset: u32,
    pub size: u32,
    pub characteristics: u32,
}

/// An import thunk's `S_THUNK32`, in its DLL's `Import:` module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ImportThunk {
    pub name: Vec<u8>,
    pub section: u16,
    pub offset: u32,
    pub size: u16,
}

/// lld-link's two modules for the import thunks of one DLL: `<dll>`, with
/// no stream, and `Import:<dll>`, whose stream holds the thunks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ImportModule {
    pub dll: String,
    /// The import library's absolute path, both modules' object name.
    pub library: String,
    pub thunks: Vec<ImportThunk>,
    /// The thunks' output section characteristics.
    pub characteristics: u32,
}

/// One DEBUG_S_CROSSSCOPEIMPORTS scope. The owner is a DBI module
/// index. Its exports name records in that module's own type or ID space.
#[derive(Debug, PartialEq, Eq)]
pub struct TypeImport {
    pub module: usize,
    pub indices: Vec<u32>,
}

#[derive(Default)]
pub struct Module<'a> {
    pub name: String,
    /// The DBI module and object file names, when not `name` for both: an
    /// archive member's module is the member, its object the archive.
    pub dbi_name: Option<(String, String)>,
    pub symbols: Vec<PublicSymbol<'a>>,
    /// Complete embedded `.debug$T` section, including the C13 signature.
    pub types: &'a [u8],
    /// Relocated DEBUG_S_SYMBOLS payloads, in input section order.
    pub codeview_symbols: Vec<Vec<u8>>,
    /// `(subsection, byte offset, string)` references into the shared /names.
    pub symbol_names: Vec<(usize, usize, String)>,
    /// Byte offsets in C13 at which an inlinee item ID must be remapped.
    pub inlinee_indices: Vec<usize>,
    /// x86 FPO frame data (DEBUG_S_FRAMEDATA records), each with its RVA
    /// final and its frame program, which /names takes, beside it.
    pub frame_data: Vec<([u8; 32], String)>,
    /// x86 FPO_DATA records (`.debug$F`), relocated.
    pub old_fpo: Vec<u8>,
    /// Relocated C13 lines, checksums, and inlinee lines, including their
    /// eight-byte subsection headers and four-byte padding.
    pub c13: Vec<u8>,
    /// Direct input ranges retained by the collector, before any type/name remapping.
    pub c13_patches: Vec<C13Patch>,
    /// `(offset in c13, source path)` patches. Object-file checksum records
    /// name their local string table; PDB records name the global `/names`
    /// table, so the four-byte ID at each offset is rewritten by the writer.
    pub checksum_names: Vec<(usize, String)>,
    pub sources: Vec<String>,
    /// The sources and the paths of `checksum_names`, where the collector
    /// interned them instead of naming each in every module.
    pub source_ids: Vec<SourceId>,
    pub checksum_ids: Vec<(usize, SourceId)>,
    /// What reading its CodeView skipped, to report as warnings.
    pub warnings: Vec<String>,
    /// Its stream, where its collector built that already.
    pub draft: Option<Result<Draft>>,
}

impl Module<'_> {
    /// Free what only its module stream reads, once that is built: what its
    /// draft reads, its symbols' name patches and its checksum names.
    pub fn release_stream_inputs(&mut self) {
        self.release_draft_inputs();
        self.symbol_names = Vec::new();
        self.checksum_names = Vec::new();
        self.checksum_ids = Vec::new();
    }

    /// Free what only the draft of its stream reads: symbols, inlinee indices,
    /// and lines unless an incremental link's patches still measure them.
    pub fn release_draft_inputs(&mut self) {
        self.codeview_symbols = Vec::new();
        self.inlinee_indices = Vec::new();
        if self.c13_patches.is_empty() {
            self.c13 = Vec::new();
        }
    }

    /// Whether it has neither symbols nor lines.
    pub fn is_debugless(&self) -> bool {
        match &self.draft {
            Some(draft) => draft.as_ref().is_ok_and(|draft| draft.debugless),
            None => self.codeview_symbols.is_empty() && self.c13.is_empty(),
        }
    }

    /// Keep the module, its public symbols and contributions, but none of
    /// its symbols, lines, frame data or source files. Its `types` stay, as
    /// the type merge's input.
    pub fn drop_debug_info(&mut self) {
        self.draft = None;
        self.codeview_symbols.clear();
        self.symbol_names.clear();
        self.inlinee_indices.clear();
        self.frame_data.clear();
        self.old_fpo.clear();
        self.c13.clear();
        self.c13_patches.clear();
        self.checksum_names.clear();
        self.sources.clear();
        self.source_ids.clear();
        self.checksum_ids.clear();
    }
}

#[derive(Clone)]
pub struct C13Patch {
    pub section: usize,
    pub input: usize,
    pub c13: usize,
    pub len: usize,
}

/// Immutable type input, in the same order as the eventual PDB modules.
#[derive(Clone, Copy)]
pub struct TypeSource<'a> {
    pub name: &'a str,
    pub types: &'a [u8],
}

pub struct ModuleStream {
    pub bytes: Vec<u8>,
    pub symbols_size: u32,
    pub c13_size: u32,
    /// File-scope S_UDT/S_CONSTANT records, carried by the global symbol
    /// stream and referenced from the module's global-reference list.
    pub globals: Vec<u8>,
    /// What the global symbols' index takes from the stream, where that was
    /// read as it was built.
    pub scan: Option<Scan>,
}

/// A module's records for the global symbols: those that its stream has, and
/// those that `ModuleStream::globals` has instead.
#[derive(Clone, Default)]
pub struct Scan {
    /// The names, and the records that are copied whole, of `selected`.
    pub bytes: Vec<u8>,
    pub selected: Vec<ScannedRecord>,
    /// By ranges of `globals`.
    pub scope_free: Vec<ScannedRecord>,
    /// Those of the types and constants: of `scope_free`, then `selected`.
    pub hashes: bald_hash_groups::List,
}

#[derive(Clone)]
pub struct ScannedRecord {
    /// Empty for a procedure, which is only referred to.
    pub record: std::ops::Range<u32>,
    pub name: std::ops::Range<u32>,
    pub offset: u32,
    pub kind: u16,
    /// The name's bucket in a hash index, and whether it is ASCII.
    pub bucket: (u16, bool),
}

/// A module's stream before the PDB's /names table is known: its references
/// to that are still to be filled in.
pub struct Draft {
    pub stream: ModuleStream,
    /// How many bytes of the stream are in the file already: `stream.bytes`
    /// are those after them.
    pub head: usize,
    /// Where each reference by a symbol lies in the stream, and which of the
    /// module's `symbol_names` it is to.
    pub symbol_names: Vec<(usize, usize)>,
    /// Where the lines, which `checksum_names` counts from, start.
    pub c13_start: usize,
    pub debugless: bool,
}

/// Allocate an exactly sized, zero-initialized output, run its population
/// callback synchronously, and release/commit any mapping before returning.
pub type OutputWriter<'a> = dyn FnMut(usize, &mut dyn FnMut(&mut [u8]) -> Result<()>) -> Result<()> + 'a;

/// Told, as the PDB is built, about how many bytes of its file there will be:
/// an output can prepare that much before the writer runs.
pub type SizeHint<'a> = dyn Fn(&bald_par::Par, usize) + Sync + 'a;

/// Bytes that others than the output still read.
pub type SharedBytes = std::sync::Arc<dyn AsRef<[u8]> + Send + Sync>;

/// Bytes that an output is to get, kept until it has them.
pub enum OutputBytes {
    Owned(Vec<u8>),
    Shared(SharedBytes),
}
impl OutputBytes {
    pub fn get(&self) -> &[u8] {
        match self {
            Self::Owned(bytes) => bytes,
            Self::Shared(bytes) => (**bytes).as_ref(),
        }
    }
}

/// Parts of some bytes, each with where the output gets it.
pub struct OutputPiece {
    pub bytes: OutputBytes,
    pub parts: Vec<(std::ops::Range<usize>, u64)>,
}

/// An output that takes pieces in any order while the rest is still made:
/// the later writer finds them there.
pub trait OutputStream: Sync {
    /// Take `piece`: next, if it is `made` for this and would otherwise wait
    /// in memory, or once nothing such is left.
    fn write(&self, piece: OutputPiece, made: bool);
    /// The output will be at least `size` bytes.
    fn reserve(&self, size: u64) {
        let _ = size;
    }
}

/// Given how long the output is at most, runs its callback once with the
/// output; or with nothing where it takes no pieces.
pub type EarlyOutput<'a> = dyn Fn(&bald_par::Par, usize, &mut dyn FnMut(Option<&dyn OutputStream>)) + Sync + 'a;

pub struct OutputWriters<'a, 'writer> {
    pub size_hint: &'a SizeHint<'writer>,
    pub early: &'a EarlyOutput<'writer>,
    pub full: &'a mut OutputWriter<'writer>,
    pub stripped: Option<&'a mut OutputWriter<'writer>>,
}

pub fn info_stream(guid: [u8; 16], named: &[(String, u32)]) -> Result<Vec<u8>> {
    injected::info_stream(guid, named)
}

pub fn begin_symbol_record<const KIND: u16>(out: &mut Vec<u8>) -> usize {
    let start = out.len();
    out.extend_from_slice(&[0, 0]);
    push16(out, KIND);
    start
}

pub fn finish_symbol_record(out: &mut Vec<u8>, start: usize) -> Result<()> {
    while !(out.len() - start).is_multiple_of(4) {
        out.push(0);
    }
    let len =
        u16::try_from(out.len() - start - 2).map_err(|e| int_context(e, "CodeView symbol record is too large"))?;
    Le::put_at::<u16>(out, start, len);
    Ok(())
}

pub fn hash_string_v1(mut bytes: &[u8]) -> u32 {
    let mut hash = 0u32;
    while bytes.len() >= 4 {
        hash ^= Le::get_at::<u32>(bytes, 0);
        bytes = &bytes[4..];
    }
    if bytes.len() >= 2 {
        hash ^= Le::get_at::<u16>(bytes, 0) as u32;
        bytes = &bytes[2..];
    }
    if let Some(&byte) = bytes.first() {
        hash ^= byte as u32;
    }
    hash |= 0x2020_2020;
    hash ^= hash >> 11;
    hash ^ (hash >> 16)
}

pub fn pad4(out: &mut Vec<u8>) {
    while !out.len().is_multiple_of(4) {
        out.push(0);
    }
}

pub fn push16(out: &mut Vec<u8>, value: u16) {
    out.extend_from_slice(&value.to_le_bytes());
}

pub fn push32(out: &mut Vec<u8>, value: u32) {
    out.extend_from_slice(&value.to_le_bytes());
}

#[cfg(test)]
mod tests {
    use super::data_crc;

    #[test]
    fn data_crc_is_llvms_jamcrc_from_zero() {
        let file = b"..123456789";
        assert_eq!(data_crc(file, 2, 9), 0x2dfd_2d88);
        // No bytes at a raw data pointer, and no pointer at all.
        assert_eq!(data_crc(file, 2, 0), 0);
        assert_eq!(data_crc(file, 0, 4), u32::MAX);
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ContributionAt {
    pub section: u16,
    pub offset: u32,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Resize {
    pub at: ContributionAt,
    pub old: u32,
    pub new: u32,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UpdateCrc {
    pub at: ContributionAt,
    pub size: u32,
    pub crc: u32,
}
