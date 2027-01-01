use bald_binary_read::endian::{ByteOrder, Le};
use bald_binary_read::{read_u32_le as rd_u32, read_u64_le as rd_u64};
use bald_cache_output_identity::{CacheOutputIdentity, DIGEST_FIELD_LEN, ENCODED_LEN, OutputDigest};
use bald_failure::Failure::{self, DoesNotFit, Malformed};
use bald_input_cache_check::{blob_check, fields_check, key_check, names_check, table_check};
#[cfg(windows)]
use bald_input_name::file_identity;
#[cfg(unix)]
use bald_input_name::metadata_identity;
use bald_input_name::{MetadataIdentity, NH_KEY_WORDS, NameHashKeys};
use bald_input_storage::LinkStorage;
use bald_input_types::{GsymMeta, SectionId, SectionNameLength};
use std::mem::{align_of, size_of};
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicU8, Ordering};
pub mod recorded;

const MAGIC: &[u8; 8] = b"BALDHCG\0";
/// Cache header: [0..8] magic, [8..12] entry len, [12..16] GsymMeta size,
/// [16..24] entry count, [24..32] total file len, [32..40] args hash
/// (0 = null path disabled), [40..44] the notes blob's `blob_check`,
/// rewritten with every note field, [44..60] full-record generation,
/// [60..64] immutable header checksum, [64..72] strict command with identical churn hash, [72..80] notes
/// blob offset, [80..88] notes blob len, [88..96] build-id descriptor
/// offset in the output, [96..100] its length, [100..101] its kind,
/// [101..104] incremental mode, recent fast-relink hint and symbol-size relocations,
/// [104..112] linker identity (see `exe_identity`), [112..120] command
/// identity with direct input paths replaced by positional markers,
/// [120..200] the output's identity: size, mtime_ns, ctime_ns, ino, dev,
/// then its digest's kind, the build-ID offset it hashed as zeros and the
/// 20-byte digest (see `OutputDigest`; one contiguous field, rewritten last
/// as a commit marker; a null link rewrites the two times).
/// [200..216] current persistent code-repair state root (zero: no proof).
/// [216..248] committed ELF replacement-state identity and its complement.
const HEADER_LEN: usize = 248;
const HEADER_ELF_STATE: usize = 216;
const OUTPUT_END: usize = 200;
const HEADER_CODE_ROOT: usize = 200;
const HEADER_ARGS: usize = 32;
const HEADER_STRICT_CHURN: usize = 64;
const HEADER_GENERATION: usize = 44;
const HEADER_STATIC_CHECK: usize = 60;
const HEADER_OUT_SIZE: usize = 120;
const HEADER_OUT_MTIME: usize = 128;
const HEADER_OUT_CTIME: usize = 136;
const HEADER_OUT_INO: usize = 144;
const HEADER_OUT_DEV: usize = 152;
const HEADER_OUT_DIGEST: usize = 160;
const OUTPUT_FIELD_LEN: usize = OUTPUT_END - HEADER_OUT_SIZE;
// The output field is CacheOutputIdentity::encode at HEADER_OUT_SIZE, its
// words in the order the header constants name, then the digest field.
const _: () = assert!(OUTPUT_FIELD_LEN == ENCODED_LEN && OUTPUT_END - HEADER_OUT_DIGEST == DIGEST_FIELD_LEN);
const _: () = assert!(
    HEADER_OUT_MTIME == HEADER_OUT_SIZE + 8
        && HEADER_OUT_CTIME == HEADER_OUT_SIZE + 16
        && HEADER_OUT_INO == HEADER_OUT_SIZE + 24
        && HEADER_OUT_DEV == HEADER_OUT_SIZE + 32
        && HEADER_OUT_DIGEST == HEADER_OUT_SIZE + 40
);
const HEADER_NOTES_CHECK: usize = 40;
const HEADER_NOTES_OFF: usize = 72;
const HEADER_NOTES_LEN: usize = 80;
const HEADER_BUILD_ID_OFF: usize = 88;
const HEADER_BUILD_ID_LEN: usize = 96;
const HEADER_BUILD_ID_KIND: usize = 100; // 0 = none, 1 = content hash, 2 = explicit
/// Identity of the bald binary that wrote this cache.
///
/// The per-file tables here are derived by linker code — fragment shard
/// layouts, `GsymMeta` contents, merge-scan blob geometry — so a cache written
/// by a different build can be internally consistent and still be misparsed by
/// this one. Every other validator checks the inputs, not the linker. A cache
/// is therefore only served to the binary that wrote it, at the cost of one
/// full relink after every linker rebuild.
const HEADER_EXE_ID: usize = 104;
const HEADER_RENAME_ARGS: usize = 112;
const HEADER_INCREMENTAL: usize = 101; // layout had --incremental slack
const HEADER_SIZE_RELOCATIONS: usize = 103;
const HEADER_RECENT_RELINK: usize = 102; // repeated-warm routing hint
/// The NH key material sits right after the header: the cached confirm
/// hashes are functions of these keys, so a warm run installs them into its
/// link-owned name-hash context before hashing anything.
const KEYS_LEN: usize = NH_KEY_WORDS * 8;
const ENTRY_LEN: usize = 152;
const ENTRIES_OFFSET: usize = HEADER_LEN + KEYS_LEN;
const ENTRY_PATH_OFF: usize = 0;
const ENTRY_PATH_LEN: usize = 8;
/// The input's `NoteTime::stamp` (ino and ctime): with size and mtime, what
/// lets its cached tables be served without reading it again.
const ENTRY_STAMP: usize = 12;
const ENTRY_SIZE: usize = 16;
const ENTRY_MTIME: usize = 24;
const ENTRY_NSYMS: usize = 32;
const ENTRY_FIRST_GLOBAL: usize = 36;
const ENTRY_STRTAB_LEN: usize = 40;
const ENTRY_KEY_CHECK: usize = 44;
const ENTRY_META_OFF: usize = 48;
const ENTRY_SYMTAB_HASH: usize = 56;
const ENTRY_META_COUNT: usize = 64;
/// `table_check` of all of the entry's derived tables and the NH keys.
const ENTRY_TABLE_CHECK: usize = 68;
const ENTRY_SIG_OFF: usize = 72;
const ENTRY_SIG_COUNT: usize = 80;
/// `blob_check` of the patch blob, refreshed by every patch that edits it.
const ENTRY_PATCH_CHECK: usize = 84;
const ENTRY_SECLENS_OFF: usize = 88;
const ENTRY_SECLENS_COUNT: usize = 96;
/// `names_check` of the tables that a re-placing patch reads.
const ENTRY_NAMES_CHECK: usize = 100;
const ENTRY_GCPRE_OFF: usize = 104;
const ENTRY_GCPRE_LEN: usize = 112;
const ENTRY_MERGESCAN_OFF: usize = 120;
const ENTRY_MERGESCAN_LEN: usize = 128;
const ENTRY_PATCH_OFF: usize = 136;
const ENTRY_PATCH_LEN: usize = 144;

/// Identity of a complete recording, distinct from the repair state.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(transparent)]
pub struct Generation(pub [u8; 16]);
/// A PE patch changes its revision while retaining the recording's generation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(transparent)]
pub struct PeRevision(pub [u8; 16]);
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(transparent)]
pub struct CodeRoot([u8; 16]);

impl CodeRoot {
    pub fn state_map(root: [u8; 16]) -> Self {
        Self(root)
    }
    /// Only PE uses the recording's generation as its repair-state identity.
    pub fn pe_generation(generation: Generation) -> Self {
        Self(generation.0)
    }
    pub fn pe_revision(revision: PeRevision) -> Self {
        Self(revision.0)
    }
    pub fn bytes(self) -> [u8; 16] {
        self.0
    }
}

/// A decoded cache header with checked encoding and in-place repair APIs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CacheHeader {
    pub generation: Generation,
    pub code_root: CodeRoot,
    pub elf_state: Option<std::num::NonZeroU128>,
    pub entry_count: usize,
    pub args_hash: u64,
    pub rename_args_hash: u64,
    pub strict_churn: recorded::StrictChurn,
    pub output: CacheOutputIdentity,
    pub notes_offset: usize,
    pub notes_len: usize,
    pub build_id_offset: u64,
    pub build_id_len: u32,
    pub build_id_kind: u8,
    pub incremental: bool,
    pub recent_relink: bool,
    /// Some input has a SIZE relocation, or refers to a function other than
    /// by its entry: moved or resized definitions take their readers along.
    pub size_relocations: bool,
}

impl CacheHeader {
    fn static_check(data: &[u8]) -> u32 {
        fields_check([
            &data[..HEADER_ARGS],
            &data[64..HEADER_RECENT_RELINK],
            &data[HEADER_SIZE_RELOCATIONS..HEADER_RENAME_ARGS],
            &data[HEADER_LEN..ENTRIES_OFFSET],
        ])
    }
    pub fn data_offset(entry_count: usize) -> Option<usize> {
        ENTRIES_OFFSET.checked_add(entry_count.checked_mul(ENTRY_LEN)?)
    }

    pub fn decode(data: &[u8]) -> Option<Self> {
        Self::decode_prefix(data, data.len())
    }

    /// [`Self::decode`] from at least the first [`Self::DATA_START`] bytes of
    /// a cache `len` bytes long.
    pub fn decode_prefix(data: &[u8], len: usize) -> Option<Self> {
        if data.len() < ENTRIES_OFFSET || &data[..8] != MAGIC {
            return None;
        }
        if rd_u32(data, HEADER_STATIC_CHECK)? != Self::static_check(data) {
            return None;
        }
        let running_exe = bald_running_build_id::exe_identity();
        if rd_u32(data, 8)? as usize != ENTRY_LEN
            || rd_u32(data, 12)? as usize != size_of::<GsymMeta>()
            || usize::try_from(rd_u64(data, 24)?).ok()? != len
            || running_exe == 0
            || rd_u64(data, HEADER_EXE_ID)? != running_exe
        {
            return None;
        }
        let header = Self {
            elf_state: bald_input_cache_check::read_revision(&data[HEADER_ELF_STATE..HEADER_LEN])?,
            code_root: CodeRoot(data.get(HEADER_CODE_ROOT..HEADER_ELF_STATE)?.try_into().ok()?),
            generation: Generation(data.get(HEADER_GENERATION..HEADER_GENERATION + 16)?.try_into().ok()?),
            entry_count: usize::try_from(rd_u64(data, 16)?).ok()?,
            args_hash: rd_u64(data, HEADER_ARGS)?,
            rename_args_hash: rd_u64(data, HEADER_RENAME_ARGS)?,
            strict_churn: recorded::StrictChurn::decode(rd_u64(data, HEADER_STRICT_CHURN)?),
            output: CacheOutputIdentity::new(
                MetadataIdentity {
                    size: rd_u64(data, HEADER_OUT_SIZE)?,
                    mtime_ns: rd_u64(data, HEADER_OUT_MTIME)?,
                    inode: rd_u64(data, HEADER_OUT_INO)?,
                    device: rd_u64(data, HEADER_OUT_DEV)?,
                },
                rd_u64(data, HEADER_OUT_CTIME)?,
            )
            .with_digest(OutputDigest::decode(data.get(HEADER_OUT_DIGEST..OUTPUT_END)?.try_into().ok()?)?),
            notes_offset: usize::try_from(rd_u64(data, HEADER_NOTES_OFF)?).ok()?,
            notes_len: usize::try_from(rd_u64(data, HEADER_NOTES_LEN)?).ok()?,
            build_id_offset: rd_u64(data, HEADER_BUILD_ID_OFF)?,
            build_id_len: rd_u32(data, HEADER_BUILD_ID_LEN)?,
            build_id_kind: data[HEADER_BUILD_ID_KIND],
            incremental: data[HEADER_INCREMENTAL] != 0,
            recent_relink: data[HEADER_RECENT_RELINK] != 0,
            size_relocations: data[HEADER_SIZE_RELOCATIONS] != 0,
        };
        (Self::data_offset(header.entry_count)? <= len).then_some(header)
    }

    pub fn decode_name_hash_keys(data: &[u8]) -> Option<[u64; NH_KEY_WORDS]> {
        let keys = data.get(HEADER_LEN..ENTRIES_OFFSET)?;
        let mut decoded = [0u64; NH_KEY_WORDS];
        for (i, key) in decoded.iter_mut().enumerate() {
            *key = rd_u64(keys, i * 8)?;
        }
        Some(decoded)
    }

    pub fn encode_into(self, name_hash_keys: &NameHashKeys, data: &mut [u8]) {
        let len = data.len();
        self.encode_prefix(name_hash_keys, data, len);
    }

    /// [`Self::encode_into`] for the first [`Self::DATA_START`] bytes of a
    /// cache `len` bytes long: what a commit that rewrites only the header
    /// and its notes writes.
    pub fn encode_prefix(self, name_hash_keys: &NameHashKeys, data: &mut [u8], len: usize) {
        debug_assert!(data.len() >= ENTRIES_OFFSET);
        data[..8].copy_from_slice(MAGIC);
        data[HEADER_ELF_STATE..HEADER_LEN].copy_from_slice(&bald_input_cache_check::revision_bytes(self.elf_state));
        data[HEADER_CODE_ROOT..HEADER_ELF_STATE].copy_from_slice(&self.code_root.0);
        data[HEADER_GENERATION..HEADER_GENERATION + 16].copy_from_slice(&self.generation.0);
        Le::put_at::<u32>(data, 8, ENTRY_LEN as u32);
        Le::put_at::<u32>(data, 12, size_of::<GsymMeta>() as u32);
        Le::put_at::<u64>(data, 16, self.entry_count as u64);
        Le::put_at::<u64>(data, 24, len as u64);
        Le::put_at::<u64>(data, HEADER_ARGS, self.args_hash);
        Le::put_at::<u64>(data, HEADER_STRICT_CHURN, self.strict_churn.encode());
        Le::put_at::<u64>(data, HEADER_RENAME_ARGS, self.rename_args_hash);
        data[HEADER_OUT_SIZE..OUTPUT_END].copy_from_slice(&self.output.encode());
        Le::put_at::<u64>(data, HEADER_NOTES_OFF, self.notes_offset as u64);
        Le::put_at::<u64>(data, HEADER_NOTES_LEN, self.notes_len as u64);
        Le::put_at::<u64>(data, HEADER_BUILD_ID_OFF, self.build_id_offset);
        Le::put_at::<u32>(data, HEADER_BUILD_ID_LEN, self.build_id_len);
        data[HEADER_BUILD_ID_KIND] = self.build_id_kind;
        data[HEADER_INCREMENTAL] = self.incremental as u8;
        data[HEADER_RECENT_RELINK] = self.recent_relink as u8;
        data[HEADER_SIZE_RELOCATIONS] = self.size_relocations as u8;
        Le::put_at::<u64>(data, HEADER_EXE_ID, bald_running_build_id::exe_identity());
        for (i, key) in name_hash_keys.words().iter().enumerate() {
            Le::put_at::<u64>(data, HEADER_LEN + i * 8, *key);
        }
        Le::put_at::<u32>(data, HEADER_STATIC_CHECK, Self::static_check(data));
    }

    pub fn elf_state_patch(value: std::num::NonZeroU128) -> CacheHeaderPatch<32> {
        CacheHeaderPatch::new::<HEADER_ELF_STATE>(bald_input_cache_check::revision_bytes(Some(value)))
    }

    /// ```compile_fail,E0308
    /// use bald_input_cache_format::{CacheHeader, Generation};
    /// CacheHeader::code_root_patch(Generation([1; 16]));
    /// ```
    pub fn code_root_patch(value: CodeRoot) -> CacheHeaderPatch<16> {
        CacheHeaderPatch::new::<HEADER_CODE_ROOT>(value.0)
    }
    pub fn generation_patch(value: Generation) -> CacheHeaderPatch<16> {
        CacheHeaderPatch::new::<HEADER_GENERATION>(value.0)
    }
    pub fn args_hash_patch(value: u64) -> CacheHeaderPatch<8> {
        CacheHeaderPatch::new::<HEADER_ARGS>(value.to_le_bytes())
    }
    pub fn rename_args_hash_patch(value: u64) -> CacheHeaderPatch<8> {
        CacheHeaderPatch::new::<HEADER_RENAME_ARGS>(value.to_le_bytes())
    }

    /// Clear the rename-tolerant hash, leaving at most a strict command.
    pub fn withdraw_rename_patch() -> CacheHeaderPatch<8> {
        Self::rename_args_hash_patch(0)
    }

    /// Clear the strict hash; after `withdraw_rename_patch` the command
    /// reads as `RecordedCommand::Unrecorded`.
    pub fn withdraw_strict_patch() -> CacheHeaderPatch<8> {
        Self::args_hash_patch(0)
    }

    pub fn output_identity_patch(identity: CacheOutputIdentity) -> CacheHeaderPatch<OUTPUT_FIELD_LEN> {
        CacheHeaderPatch::new::<HEADER_OUT_SIZE>(identity.encode())
    }

    /// The output's mtime and ctime, which a null link's touch moves.
    pub fn output_times_patch(mtime_ns: u64, ctime_ns: u64) -> CacheHeaderPatch<16> {
        let mut bytes = [0u8; 16];
        bytes[..8].copy_from_slice(&mtime_ns.to_le_bytes());
        bytes[8..].copy_from_slice(&ctime_ns.to_le_bytes());
        CacheHeaderPatch::new::<HEADER_OUT_MTIME>(bytes)
    }

    pub fn recent_relink_patch(value: bool) -> CacheHeaderPatch<1> {
        CacheHeaderPatch::new::<HEADER_RECENT_RELINK>([value as u8])
    }

    /// The bytes before the entries: what [`Self::notes_span`] reads.
    pub const PREFIX_LEN: usize = HEADER_LEN;

    /// The header and name-hash keys, which come before the entries.
    pub const DATA_START: usize = ENTRIES_OFFSET;

    /// The notes blob's (offset, len), from a cache's first
    /// [`Self::PREFIX_LEN`] bytes.
    pub fn notes_span(prefix: &[u8]) -> Option<(usize, usize)> {
        Some((
            usize::try_from(rd_u64(prefix, HEADER_NOTES_OFF)?).ok()?,
            usize::try_from(rd_u64(prefix, HEADER_NOTES_LEN)?).ok()?,
        ))
    }

    /// The check of `notes`, the whole notes blob as it now stands. Every
    /// write to a note field writes this after it: a cache whose notes do
    /// not match it proves nothing.
    pub fn notes_check_patch(notes: &[u8]) -> CacheHeaderPatch<4> {
        CacheHeaderPatch::new::<HEADER_NOTES_CHECK>(blob_check(notes).to_le_bytes())
    }
}

/// Write the notes check of `data`, a whole cache image with its notes in
/// place.
pub fn seal_notes(data: &mut [u8]) -> Result<(), Failure> {
    let patch = notes_seal(data).ok_or(Malformed)?;
    data.get_mut(patch.offset()..patch.offset() + 4).ok_or(Malformed)?.copy_from_slice(patch.bytes());
    Ok(())
}

/// The notes check of `data`, for a caller that stores it itself.
pub fn notes_seal(data: &[u8]) -> Option<CacheHeaderPatch<4>> {
    let (offset, len) = CacheHeader::notes_span(data)?;
    Some(CacheHeader::notes_check_patch(data.get(offset..offset.checked_add(len)?)?))
}

pub struct CacheHeaderPatch<const N: usize> {
    offset: usize,
    bytes: [u8; N],
}

impl<const N: usize> CacheHeaderPatch<N> {
    const fn new<const OFFSET: usize>(bytes: [u8; N]) -> Self {
        Self { offset: OFFSET, bytes }
    }

    pub const fn offset(&self) -> usize {
        self.offset
    }

    pub const fn bytes(&self) -> &[u8; N] {
        &self.bytes
    }
}

/// The fixed-width portion of one cache entry. Variable-sized data remains in
/// the main cache buffer and is addressed by these offsets and lengths.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CacheEntryRecord {
    pub path_offset: usize,
    pub path_len: usize,
    pub size: u64,
    pub mtime_ns: u64,
    pub stamp: u32,
    pub symbol_count: u32,
    pub first_global: u32,
    pub string_table_len: u64,
    pub metadata_offset: usize,
    pub symbol_table_hash: u64,
    pub metadata_count: usize,
    pub signature_offset: usize,
    pub signature_count: usize,
    pub section_lengths_offset: usize,
    pub section_lengths_count: usize,
    pub gc_precompute_offset: usize,
    pub gc_precompute_len: usize,
    pub merge_scan_offset: usize,
    pub merge_scan_len: usize,
    pub patch_offset: usize,
    pub patch_len: usize,
}

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DecodedCacheEntry {
    wire_offset: usize,
    record: CacheEntryRecord,
}

const _: [(); std::mem::size_of::<(usize, CacheEntryRecord)>()] = [(); std::mem::size_of::<DecodedCacheEntry>()];

impl CacheEntryRecord {
    fn decode_at(data: &[u8], index: usize) -> Option<DecodedCacheEntry> {
        let offset = entry_offset(index)?;
        let entry = data.get(offset..offset.checked_add(ENTRY_LEN)?)?;
        Some(DecodedCacheEntry {
            wire_offset: offset,
            record: Self {
                path_offset: usize::try_from(rd_u64(entry, ENTRY_PATH_OFF)?).ok()?,
                path_len: rd_u32(entry, ENTRY_PATH_LEN)? as usize,
                size: rd_u64(entry, ENTRY_SIZE)?,
                mtime_ns: rd_u64(entry, ENTRY_MTIME)?,
                stamp: rd_u32(entry, ENTRY_STAMP)?,
                symbol_count: rd_u32(entry, ENTRY_NSYMS)?,
                first_global: rd_u32(entry, ENTRY_FIRST_GLOBAL)?,
                string_table_len: u64::from(rd_u32(entry, ENTRY_STRTAB_LEN)?),
                metadata_offset: usize::try_from(rd_u64(entry, ENTRY_META_OFF)?).ok()?,
                symbol_table_hash: rd_u64(entry, ENTRY_SYMTAB_HASH)?,
                metadata_count: rd_u32(entry, ENTRY_META_COUNT)? as usize,
                signature_offset: usize::try_from(rd_u64(entry, ENTRY_SIG_OFF)?).ok()?,
                signature_count: rd_u32(entry, ENTRY_SIG_COUNT)? as usize,
                section_lengths_offset: usize::try_from(rd_u64(entry, ENTRY_SECLENS_OFF)?).ok()?,
                section_lengths_count: rd_u32(entry, ENTRY_SECLENS_COUNT)? as usize,
                gc_precompute_offset: usize::try_from(rd_u64(entry, ENTRY_GCPRE_OFF)?).ok()?,
                gc_precompute_len: rd_u32(entry, ENTRY_GCPRE_LEN)? as usize,
                merge_scan_offset: usize::try_from(rd_u64(entry, ENTRY_MERGESCAN_OFF)?).ok()?,
                merge_scan_len: rd_u32(entry, ENTRY_MERGESCAN_LEN)? as usize,
                patch_offset: usize::try_from(rd_u64(entry, ENTRY_PATCH_OFF)?).ok()?,
                patch_len: rd_u32(entry, ENTRY_PATCH_LEN)? as usize,
            },
        })
    }

    pub fn encode_at(self, data: &mut [u8], index: usize) -> Option<usize> {
        let offset = entry_offset(index)?;
        let entry = data.get_mut(offset..offset.checked_add(ENTRY_LEN)?)?;
        Le::put_at::<u64>(entry, ENTRY_PATH_OFF, self.path_offset as u64);
        Le::put_at::<u32>(entry, ENTRY_PATH_LEN, u32::try_from(self.path_len).ok()?);
        Le::put_at::<u64>(entry, ENTRY_SIZE, self.size);
        Le::put_at::<u64>(entry, ENTRY_MTIME, self.mtime_ns);
        Le::put_at::<u32>(entry, ENTRY_STAMP, self.stamp);
        Le::put_at::<u32>(entry, ENTRY_NSYMS, self.symbol_count);
        Le::put_at::<u32>(entry, ENTRY_FIRST_GLOBAL, self.first_global);
        Le::put_at::<u32>(entry, ENTRY_STRTAB_LEN, u32::try_from(self.string_table_len).ok()?);
        Le::put_at::<u64>(entry, ENTRY_META_OFF, self.metadata_offset as u64);
        Le::put_at::<u64>(entry, ENTRY_SYMTAB_HASH, self.symbol_table_hash);
        Le::put_at::<u32>(entry, ENTRY_META_COUNT, u32::try_from(self.metadata_count).ok()?);
        Le::put_at::<u64>(entry, ENTRY_SIG_OFF, self.signature_offset as u64);
        Le::put_at::<u32>(entry, ENTRY_SIG_COUNT, u32::try_from(self.signature_count).ok()?);
        Le::put_at::<u64>(entry, ENTRY_SECLENS_OFF, self.section_lengths_offset as u64);
        Le::put_at::<u32>(entry, ENTRY_SECLENS_COUNT, u32::try_from(self.section_lengths_count).ok()?);
        Le::put_at::<u64>(entry, ENTRY_GCPRE_OFF, self.gc_precompute_offset as u64);
        Le::put_at::<u32>(entry, ENTRY_GCPRE_LEN, u32::try_from(self.gc_precompute_len).ok()?);
        Le::put_at::<u64>(entry, ENTRY_MERGESCAN_OFF, self.merge_scan_offset as u64);
        Le::put_at::<u32>(entry, ENTRY_MERGESCAN_LEN, u32::try_from(self.merge_scan_len).ok()?);
        Le::put_at::<u64>(entry, ENTRY_PATCH_OFF, self.patch_offset as u64);
        Le::put_at::<u32>(entry, ENTRY_PATCH_LEN, u32::try_from(self.patch_len).ok()?);
        Some(offset)
    }

    pub fn mtime_field_offset(entry_offset: usize) -> Option<usize> {
        entry_offset.checked_add(ENTRY_MTIME)
    }

    /// An entry's patch-blob checksum field, from its mtime field.
    pub fn patch_check_field_offset(mtime_field_offset: usize) -> usize {
        mtime_field_offset - ENTRY_MTIME + ENTRY_PATCH_CHECK
    }

    /// Checksum entry `index`'s regions of `data`, a whole cache image with
    /// its keys and every region written, into the entry's check fields.
    pub fn seal_at(data: &mut [u8], index: usize, key_seed: Option<u32>) -> Result<(), Failure> {
        let DecodedCacheEntry { wire_offset, record } = Self::decode_at(data, index).ok_or(Malformed)?;
        let region = |offset: usize, len: usize| data.get(offset..offset.checked_add(len)?);
        let keys = data.get(HEADER_LEN..ENTRIES_OFFSET).ok_or(Malformed)?;
        let names = names_check([
            region(record.metadata_offset, record.metadata_count.checked_mul(size_of::<GsymMeta>()).ok_or(DoesNotFit)?)
                .ok_or(Malformed)?,
            region(
                record.signature_offset,
                record.signature_count.checked_mul(size_of::<GsymMeta>()).ok_or(DoesNotFit)?,
            )
            .ok_or(Malformed)?,
            region(
                record.section_lengths_offset,
                record.section_lengths_count.checked_mul(size_of::<u32>()).ok_or(DoesNotFit)?,
            )
            .ok_or(Malformed)?,
        ]);
        let tables = table_check(
            names,
            key_seed.unwrap_or_else(|| blob_check(keys)),
            [
                region(record.gc_precompute_offset, record.gc_precompute_len).ok_or(Malformed)?,
                region(record.merge_scan_offset, record.merge_scan_len).ok_or(Malformed)?,
            ],
        );
        let patch = blob_check(region(record.patch_offset, record.patch_len).ok_or(Malformed)?);
        let entry =
            data.get_mut(wire_offset..wire_offset.checked_add(ENTRY_LEN).ok_or(DoesNotFit)?).ok_or(Malformed)?;
        Le::put_at::<u32>(entry, ENTRY_NAMES_CHECK, names);
        Le::put_at::<u32>(entry, ENTRY_TABLE_CHECK, tables);
        Le::put_at::<u32>(entry, ENTRY_PATCH_CHECK, patch);
        let path = region_path(data, record.path_offset, record.path_len).ok_or(Malformed)?;
        let check = entry_key_check(data, wire_offset, path).ok_or(Malformed)?;
        Le::put_at::<u32>(data, wire_offset + ENTRY_KEY_CHECK, check);
        Ok(())
    }

    /// An entry's stamp field, from its mtime field.
    pub fn stamp_field_offset(mtime_field_offset: usize) -> usize {
        mtime_field_offset - ENTRY_MTIME + ENTRY_STAMP
    }
}
fn region_path(data: &[u8], offset: usize, len: usize) -> Option<&[u8]> {
    data.get(offset..offset.checked_add(len)?)
}
fn entry_key_check(data: &[u8], offset: usize, path: &[u8]) -> Option<u32> {
    let mut entry: [u8; ENTRY_LEN] = region_path(data, offset, ENTRY_LEN)?.try_into().ok()?;
    // Exclude only fields that timestamp refreshes and patch commits rewrite.
    // One stack copy and hash keeps descriptor validation cheap on null links.
    for range in [12..16, 24..32, 44..48, 84..88] {
        entry[range].fill(0);
    }
    Some(blob_check(path) ^ blob_check(&entry))
}

fn entry_offset(index: usize) -> Option<usize> {
    ENTRIES_OFFSET.checked_add(index.checked_mul(ENTRY_LEN)?)
}

/// Identity of a whole regular input file, as the load path saw it.
#[derive(Clone, Copy)]
pub struct Key<'link> {
    pub racy: bool,
    pub path: &'link str,
    pub mtime_ns: u64,
    pub stamp: u32,
}

/// Tables a link kept of an input's symbols and sections.
#[derive(Clone, Copy)]
pub struct CachedTables<'link> {
    pub globals: &'link [GsymMeta],
    pub comdat_signatures: &'link [GsymMeta],
    pub section_name_lengths: &'link [SectionNameLength],
}

/// Whether a region was compared with its checksum in this link.
#[derive(Default)]
struct Checked(AtomicU8);

impl Checked {
    const INTACT: u8 = 1;
    const DAMAGED: u8 = 2;

    /// Compare once. Threads that ask at the same time get the same answer.
    #[inline]
    fn intact(&self, compare: impl FnOnce() -> bool) -> bool {
        match self.0.load(Ordering::Relaxed) {
            Self::INTACT => true,
            Self::DAMAGED => false,
            _ => {
                let intact = compare();
                self.0.store(if intact { Self::INTACT } else { Self::DAMAGED }, Ordering::Relaxed);
                intact
            }
        }
    }

    fn damaged(&self) -> bool {
        self.0.load(Ordering::Relaxed) == Self::DAMAGED
    }
}

pub struct EntryView<'link> {
    /// Checksums written with the entry (see `CacheEntryRecord::seal_at`):
    /// a cache damaged on disk must be ignored, not trusted.
    table_check: u32,
    pub patch_check: u32,
    pub size: u64,
    pub mtime_ns: u64,
    pub stamp: u32,
    pub nsyms: u32,
    pub first_global: u32,
    pub strtab_len: u64,
    pub symtab_hash: u64,
    tables: CachedTables<'link>,
    names_check: u32,
    names_read: Checked,
    pub gcpre: &'link [u8],
    pub mergescan: &'link [u8],
    /// Patch-support blob (written by `PatchBlobPlan`); empty when absent.
    patch: &'link [u8],
    patch_read: Checked,
    /// Absolute file offset of this entry's fixed record, for in-place
    /// mtime repair after a successful patch.
    pub entry_off: usize,
    /// Absolute cache-file path field, rewritten after a content-proven
    /// same-length positional rename.
    pub path_off: usize,
    pub path_len: usize,
    /// Set when this entry passed all validators during THIS run's parse;
    /// gates the gc-precompute and merge-scan blobs, consumed after parse.
    pub validated: AtomicBool,
}

impl<'link> std::ops::Deref for Loaded<'link> {
    type Target = bald_input_cache_notes::NotesRegion<'link>;
    fn deref(&self) -> &Self::Target {
        &self.note_region
    }
}

pub struct Loaded<'link> {
    entries: &'link [u8],
    pub generation: [u8; 16],
    pub code_root: [u8; 16],
    pub elf_state: Option<std::num::NonZeroU128>,
    pub index: bald_input_cache_index::Index<'link, EntryView<'link>>,
    /// Check of the copied keys installed in this link's name-hash context.
    pub key_check: u32,
    /// Null-link header state from the previous link (see module docs).
    pub args_hash: u64,
    pub rename_args_hash: u64,
    pub strict_churn: recorded::StrictChurn,
    pub out_size: u64,
    pub out_mtime_ns: u64,
    pub out_ino: u64,
    pub out_dev: u64,
    pub out_ctime_ns: u64,
    pub out_digest: Option<OutputDigest>,
    note_region: bald_input_cache_notes::NotesRegion<'link>,
    /// Base address of the cache mapping, for slice -> file-offset math.
    pub base: usize,
    /// The mapped file's identity. In-place updates write only to this file:
    /// another link may have renamed a new cache over the path since.
    pub file: MetadataIdentity,
    pub bid_off: u64,
    pub bid_len: u32,
    pub bid_kind: u8,
    pub incremental: bool,
    pub recent_relink: bool,
    pub size_relocations: bool,
}

impl<'link> Loaded<'link> {
    pub fn pe_identity(&self) -> (Generation, PeRevision) {
        (Generation(self.generation), PeRevision(self.code_root))
    }
    /// Whether every region that [`EntryView::tables`] and
    /// [`EntryView::patch`] were asked for in this link was as written. A
    /// patch asks before it writes anything.
    pub fn reads_intact(&self) -> bool {
        !self.index.values().any(|entry| entry.names_read.damaged() || entry.patch_read.damaged())
    }
    pub fn recorded_command(&self) -> recorded::RecordedCommand {
        recorded::RecordedCommand::decode(self.args_hash, self.rename_args_hash)
    }
    /// Refresh only the path binding after a proved positional rename.
    pub fn renamed_key_check(&self, entry: &EntryView<'_>, old: &[u8], new: &[u8]) -> Option<(usize, u32)> {
        let offset = entry.entry_off + ENTRY_KEY_CHECK;
        let check = rd_u32(self.entries, offset.checked_sub(ENTRIES_OFFSET)?)?;
        Some((offset, check ^ blob_check(old) ^ blob_check(new)))
    }
    pub fn output(&self) -> CacheOutputIdentity {
        CacheOutputIdentity::new(
            MetadataIdentity {
                size: self.out_size,
                mtime_ns: self.out_mtime_ns,
                inode: self.out_ino,
                device: self.out_dev,
            },
            self.out_ctime_ns,
        )
        .with_digest(self.out_digest)
    }
}

impl<'link> EntryView<'link> {
    /// The tables as they are in the file. The caller has to look at
    /// [`Self::tables_intact`] before it relies on them.
    pub fn unchecked_tables(&self) -> CachedTables<'link> {
        self.tables
    }

    /// The tables, or empty ones if they are damaged. No caller can tell those
    /// from an input without symbols: [`Loaded::reads_intact`] does.
    pub fn tables(&self) -> CachedTables<'link> {
        if self.names_read.intact(|| self.names() == self.names_check) {
            self.tables
        } else {
            CachedTables { globals: &[], comdat_signatures: &[], section_name_lengths: &[] }
        }
    }

    pub fn meta(&self) -> &'link [GsymMeta] {
        self.tables().globals
    }

    pub fn sig(&self) -> &'link [GsymMeta] {
        self.tables().comdat_signatures
    }

    pub fn seclens(&self) -> &'link [SectionNameLength] {
        self.tables().section_name_lengths
    }

    /// The patch blob, or nothing if it is damaged, like [`Self::tables`].
    pub fn patch(&self) -> &'link [u8] {
        if self.patch_read.intact(|| self.patch_intact()) { self.patch } else { &[] }
    }

    /// The patch blob as it is in the file, to look for its kind or its place.
    pub fn unchecked_patch(&self) -> &'link [u8] {
        self.patch
    }

    fn names(&self) -> u32 {
        let as_bytes = bytemuck::cast_slice::<GsymMeta, u8>;
        names_check([
            as_bytes(self.tables.globals),
            as_bytes(self.tables.comdat_signatures),
            bytemuck::cast_slice(self.tables.section_name_lengths),
        ])
    }

    pub fn tables_intact(&self, key_seed: u32) -> bool {
        self.table_check == table_check(self.names(), key_seed, [self.gcpre, self.mergescan])
    }

    pub fn patch_intact(&self) -> bool {
        self.patch_check == blob_check(self.patch)
    }
}

/// One merge section's scan result, recorded for the cache rewrite. The
/// byte slices are Pod casts of the arena (or cache-mmap) tables.
#[derive(Clone, Copy)]
pub struct MergeScanSec<'link> {
    pub shndx: SectionId,
    pub offsets: &'link [u8],
    /// The fragments too long for their records to give their length.
    pub long: &'link [[u8; 8]],
    pub order: &'link [[u8; 2]],
    pub frags: &'link [[u8; 20]],
    /// The fragment records carry their second hash.
    pub hashed2: bool,
}

/// The notes, or none if they are not as the last link sealed them: those
/// cannot prove output reuse.
fn sealed_notes(data: &[u8], offset: usize, len: usize) -> &[u8] {
    match (region_path(data, offset, len), rd_u32(data, HEADER_NOTES_CHECK)) {
        (Some(notes), Some(check)) if check == blob_check(notes) => notes,
        _ => &[],
    }
}

/// The bytes that an entry points to.
struct Regions<'a> {
    path: &'a [u8],
    meta: &'a [u8],
    sig: &'a [u8],
    seclens: &'a [u8],
    gcpre: &'a [u8],
    mergescan: &'a [u8],
    patch: &'a [u8],
}

/// The checksums that an entry has of these bytes, not compared yet.
struct Checks {
    names: u32,
    tables: u32,
    patch: u32,
}

struct CacheRow<'a> {
    offset: usize,
    record: CacheEntryRecord,
    regions: Regions<'a>,
    checks: Checks,
}

fn aligned(data: &[u8], offset: usize, len: usize, align: usize) -> Option<&[u8]> {
    if !offset.is_multiple_of(align) {
        return None;
    }
    region_path(data, offset, len)
}

/// Entry `index` of a cache. The outer option is none if the entry reaches
/// outside of the file, the inner one if it is damaged.
fn row_at(data: &[u8], index: usize) -> Option<Option<CacheRow<'_>>> {
    let DecodedCacheEntry { wire_offset: offset, record } = CacheEntryRecord::decode_at(data, index)?;
    let path = region_path(data, record.path_offset, record.path_len)?;
    if entry_key_check(data, offset, path)? != rd_u32(data, offset + ENTRY_KEY_CHECK)? {
        return Some(None);
    }
    let meta_len = record.metadata_count.checked_mul(size_of::<GsymMeta>())?;
    let sig_len = record.signature_count.checked_mul(size_of::<GsymMeta>())?;
    let seclens_len = record.section_lengths_count.checked_mul(size_of::<u32>())?;
    let regions = Regions {
        path,
        meta: aligned(data, record.metadata_offset, meta_len, align_of::<GsymMeta>())?,
        sig: aligned(data, record.signature_offset, sig_len, align_of::<GsymMeta>())?,
        seclens: aligned(data, record.section_lengths_offset, seclens_len, align_of::<SectionNameLength>())?,
        gcpre: aligned(data, record.gc_precompute_offset, record.gc_precompute_len, 8)?,
        mergescan: aligned(data, record.merge_scan_offset, record.merge_scan_len, 8)?,
        patch: aligned(data, record.patch_offset, record.patch_len, 8)?,
    };
    let checks = Checks {
        names: rd_u32(data, offset + ENTRY_NAMES_CHECK)?,
        tables: rd_u32(data, offset + ENTRY_TABLE_CHECK)?,
        patch: rd_u32(data, offset + ENTRY_PATCH_CHECK)?,
    };
    Some(Some(CacheRow { offset, record, regions, checks }))
}

pub fn load<'link>(storage: &'link LinkStorage, path: &Path) -> Option<Loaded<'link>> {
    let file = std::fs::File::open(path).ok()?;
    // SAFETY: standard mmap caveat; a concurrently rewritten cache is
    // replaced by rename, so an open mapping stays consistent.
    let mmap = unsafe { memmap2::Mmap::map(&file) }.ok()?;
    let metadata = file.metadata().ok()?;
    #[cfg(unix)]
    let identity = metadata_identity(&metadata);
    #[cfg(windows)]
    let identity = file_identity(&file, &metadata)?;
    let data: &[u8] = &mmap;
    let header = CacheHeader::decode(data)?;
    // Cached confirm hashes require these NH keys. Reject a cache if a
    // different key was already installed before reading its tables.
    let keys = CacheHeader::decode_name_hash_keys(data)?;
    if !storage.name_hash().install(&keys) {
        return None;
    }
    let count = header.entry_count;
    let data: &'link [u8] = storage.retain(mmap);
    let notes = sealed_notes(data, header.notes_offset, header.notes_len);
    if !bald_input_cache_notes::environment::valid_notes(notes) {
        return None;
    }
    use bald_input_cache_index::Decision;
    let row = |i: usize| -> Decision<(&'link [u8], EntryView<'link>)> {
        let Some(row) = row_at(data, i) else {
            return Decision::Invalid;
        };
        let Some(CacheRow { offset, record: entry, regions, checks }) = row else {
            return Decision::Skip;
        };
        Decision::Index((
            regions.path,
            EntryView {
                table_check: checks.tables,
                patch_check: checks.patch,
                size: entry.size,
                mtime_ns: entry.mtime_ns,
                stamp: entry.stamp,
                nsyms: entry.symbol_count,
                first_global: entry.first_global,
                strtab_len: entry.string_table_len,
                symtab_hash: entry.symbol_table_hash,
                tables: CachedTables {
                    globals: bytemuck::cast_slice(regions.meta),
                    comdat_signatures: bytemuck::cast_slice(regions.sig),
                    section_name_lengths: bytemuck::cast_slice(regions.seclens),
                },
                names_check: checks.names,
                names_read: Checked::default(),
                gcpre: regions.gcpre,
                mergescan: regions.mergescan,
                patch: regions.patch,
                patch_read: Checked::default(),
                entry_off: offset,
                path_off: entry.path_offset,
                path_len: entry.path_len,
                validated: AtomicBool::new(false),
            },
        ))
    };
    // An input named twice has one entry for its copies: patch none.
    let withhold = |view: &mut EntryView<'link>| (view.patch, view.patch_check) = (&view.patch[..0], blob_check(&[]));
    let index = bald_input_cache_index::Index::decoded(count, row, withhold)?;
    Some(Loaded {
        entries: data.get(ENTRIES_OFFSET..CacheHeader::data_offset(header.entry_count)?)?,
        generation: header.generation.0,
        code_root: header.code_root.0,
        elf_state: header.elf_state,
        file: identity,
        index,
        key_check: key_check(&keys),
        args_hash: header.args_hash,
        rename_args_hash: header.rename_args_hash,
        strict_churn: header.strict_churn,
        out_size: header.output.identity().size,
        out_mtime_ns: header.output.identity().mtime_ns,
        out_ino: header.output.identity().inode,
        out_dev: header.output.identity().device,
        out_ctime_ns: header.output.ctime_ns(),
        out_digest: header.output.digest(),
        note_region: bald_input_cache_notes::NotesRegion { notes, notes_off: header.notes_offset },
        base: data.as_ptr() as usize,
        bid_off: header.build_id_offset,
        bid_len: header.build_id_len,
        bid_kind: header.build_id_kind,
        incremental: header.incremental,
        recent_relink: header.recent_relink,
        size_relocations: header.size_relocations,
    })
}
