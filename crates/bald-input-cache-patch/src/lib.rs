//! Patch changed objects into an existing output.
//!
//! A changed object whose shape is unchanged — identical section table,
//! symbol table, string tables, relocation sections, merge/eh-frame/note
//! content — and whose byte drift stays outside every relocation window can
//! be patched into the existing output: copy the new section bytes into
//! their recorded slots and restore the previously-applied bytes over each
//! relocation window. With all link-visible state identical, the result is
//! byte-identical to a full relink by construction: relaxation decisions
//! read only window bytes (identical), applied values depend only on
//! unchanged state, and non-window bytes are the raw input copy.

use bald_elf_types::Arch;
use bald_input_cache_fingerprint::decode_patch_blob;
use bald_input_fingerprint::SectionCheck;
use bald_input_patch_bytes::InputBytes;
use bald_input_patch_spans::GapCopy;
use bald_input_patch_spans::union::WindowUnion;
use bald_input_types::SectionId;

pub enum PatchMode {
    /// Same size: copy the new bytes, restore the previously-applied
    /// output bytes over every window range (section-relative). `zero_to`
    /// optionally refills the tail; ordinary body patches preserve it.
    Window { windows: WindowUnion, zero_to: u64 },
    /// Copy selected gaps outside the relocation windows. Relaxed sections
    /// shift these spans past deleted bytes; ordinary sections may omit
    /// spans already equal to the output. Window bytes stay intact.
    /// `zero_to` as for `Window`.
    Gaps { copies: Vec<GapCopy>, zero_to: u64 },
    /// Small in-place field repairs in the output — st_size in the symtab,
    /// pc_range in the rebuilt .eh_frame. Runs alongside the section patches.
    FieldWrites { writes: Vec<FieldWrite> },
    /// --incremental size drift within the same slot: copy `new_size` new
    /// bytes, zero the slot tail, and transplant each relocation's stored
    /// value from its old output offset to its new one (PC-relative values
    /// shift by the offset delta; absolute values copy verbatim).
    Resize {
        new_size: u64,
        slot: u64,
        transplants: Vec<bald_input_patch_relocs::RelocTransplant>,
        /// Absolute cache-file range of the stored rela snapshot, and the
        /// NEW rela bytes to write over it on commit (equal length —
        /// enforced by the pairwise check).
        snapshot_file_off: usize,
        new_rela: Vec<u8>,
    },
}

/// Section writes use their existing context bounds; symbol names require
/// the explicit non-allocated symbol-string-table contract.
#[repr(u8)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum FieldTarget {
    Section,
    SymbolName,
}
#[repr(C)]
#[derive(Clone, Copy)]
pub struct FieldWrite {
    pub output_offset: u64,
    pub value: u64,
    pub width: u8,
    pub target: FieldTarget,
}

const _: [(); std::mem::size_of::<(u64, u64, u8)>()] = [(); std::mem::size_of::<FieldWrite>()];

/// Output work is absent for a metadata-only refresh.
pub struct PatchSec {
    pub output: Option<OutputPatch>,
    pub section_hash: Option<SectionHash>,
    pub window_hash: Option<WindowHash>,
}
pub struct OutputPatch {
    pub out_off: Option<u64>,
    pub size: u64,
    pub src_off: usize,
    pub mode: PatchMode,
}
pub struct SectionHash {
    pub offset: usize,
    pub value: u64,
}
pub struct WindowHash {
    pub offset: usize,
    pub value: u64,
}
pub struct PatchFile {
    pub protected_tails: Vec<bald_input_patch_spans::ProtectedTail>,
    /// Numeric-equivalent routes awaiting authoritative target proof.
    pub route_changes: Vec<bald_elf_incr_route::Change>,
    pub member_drifts: Option<Box<[bald_elf_drift::Member]>>,
    /// The current jump graph or its discovery gate changed.
    pub branches_changed: bool,
    pub symbol_sizes_changed: bool,
    pub path: String,
    pub data: InputBytes,
    pub input_size: u64,
    pub secs: Vec<PatchSec>,
    /// Every section whose bytes or size drifted, placed in the output or not.
    pub drifted: Vec<SectionId>,
    pub symsize_commits: Vec<SymbolSizeCommit>,
    /// The size, timestamp and hash belong to one cache note.
    ///
    /// ```compile_fail,E0308
    /// fn mix(file: &mut bald_input_cache_patch::PatchFile, other: &bald_input_cache_patch::PatchFile) {
    ///     file.note = other.note.hash();
    /// }
    /// ```
    pub note: NoteFields,
    pub entry_mtime_off: usize,
    pub new_chash: u64,
    /// The patch blob's checksum once the commit's writes land in it.
    pub new_patch_check: u32,
    /// Checksums and packed header words to publish with the input transaction.
    pub additional_checks: Vec<(usize, u32)>,
    /// Same-length cache keys to rewrite: renamed archive members.
    pub key_renames: Vec<(usize, Box<[u8]>)>,
    /// Metadata proven stable across the parallel object read. Large mapped
    /// commits use it directly instead of re-statting every path serially.
    pub verified_time: Option<bald_input_name::NoteTime>,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct SymbolSizeCommit {
    pub cache_offset: usize,
    pub size: u32,
}

const _: [(); std::mem::size_of::<(usize, u32)>()] = [(); std::mem::size_of::<SymbolSizeCommit>()];

#[repr(C)]
#[derive(Clone, Copy)]
pub struct BuildIdDescriptor {
    pub output_offset: u64,
    pub len: u32,
}

const _: [(); std::mem::size_of::<(u64, u32)>()] = [(); std::mem::size_of::<BuildIdDescriptor>()];

/// The DWARF sections `.gdb_index` is built from, without `.debug_`.
const GDB_INDEX_SOURCES: [&[u8]; 8] =
    [b"info", b"abbrev", b"ranges", b"rnglists", b"addr", b"types", b"gnu_pubnames", b"gnu_pubtypes"];

/// Output sections consumed by the DWARF address and public-name index.
pub fn is_gdb_index_source(name: &[u8]) -> bool {
    name.strip_prefix(b".debug_")
        .or_else(|| name.strip_prefix(b".zdebug_"))
        .is_some_and(|base| GDB_INDEX_SOURCES.contains(&base))
}

impl PatchFile {
    pub fn outputs(&self) -> impl Iterator<Item = &OutputPatch> {
        self.secs.iter().filter_map(|s| s.output.as_ref())
    }

    /// Option-specific facts are needed only by the corresponding ELF guard.
    pub fn facts(&self) -> bald_elf_drift::Facts {
        let Some(members) = self.member_drifts.as_deref() else {
            return bald_elf_drift::Facts::classify(&self.data, &self.drifted);
        };
        let mut facts = bald_elf_drift::Facts::default();
        for member in members {
            let Some(data) = self.data.get(member.data.clone()) else {
                return bald_elf_drift::Facts::unknown();
            };
            facts.merge(bald_elf_drift::Facts::classify(data, &member.sections));
        }
        facts
    }

    /// Preserve file selectors and section ids for every changed archive member.
    pub fn drifts(&self, matches: impl Fn(&str, &[u8], u64) -> bool) -> bool {
        match self.member_drifts.as_deref() {
            Some(members) => members.iter().any(|member| {
                self.data.get(member.data.clone()).is_none_or(|data| {
                    bald_elf_drift::matches(data, &member.sections, |name, flags| matches(&member.path, name, flags))
                })
            }),
            None => bald_elf_drift::matches(&self.data, &self.drifted, |name, flags| matches(&self.path, name, flags)),
        }
    }
}

/// One regenerated CTF dictionary, with an independently validated output section.
pub struct Metadata {
    pub section: usize,
    pub offset: u64,
    pub bytes: Vec<u8>,
}

pub struct PatchPlan {
    pub lld: bool,
    /// Regenerated non-allocated CTF bytes, bounded by the existing section.
    pub metadata: Option<Box<Metadata>>,
    /// Pre-transformation code bytes needed by relocation-window restoration.
    pub originals: Vec<FieldWrite>,
    /// Proven instruction repairs applied after native copies and relocations.
    pub repairs: Vec<FieldWrite>,
    /// Code transformations applied after copying and before the build-id.
    pub code_rewrites: Vec<std::sync::Arc<bald_code_rewrite::LandingPads>>,
    pub files: Vec<PatchFile>,
    /// Present only for content-hash style ids, which must be recomputed
    /// after a patch.
    pub build_id: Option<BuildIdDescriptor>,
}

impl PatchPlan {
    /// Whether applying the plan would leave `.gdb_index` stale. A patch
    /// keeps layout and symbols, so with the index's source sections
    /// unchanged the output's index is still exact.
    pub fn changes_gdb_index_sources(&self, is_source: impl Fn(&str, &[u8], u64) -> bool) -> bool {
        self.files.iter().any(|file| file.drifts(&is_source))
    }

    /// Whether the plan changes a DWARF section. Compressed output sections
    /// are written from blobs rather than copy jobs, so a patch would leave
    /// them stale.
    pub fn changes_debug_sections(&self) -> bool {
        self.files.iter().any(|file| file.facts().debug())
    }

    /// Whether the plan resizes a section in its slot, which moves the
    /// relocations past the resize that `--emit-relocs` wrote out.
    pub fn resizes(&self) -> bool {
        (self.files.iter().flat_map(|file| &file.secs))
            .filter_map(|s| s.output.as_ref())
            .any(|section| matches!(section.mode, PatchMode::Resize { .. }))
    }
}

pub struct CachedPatch<'a> {
    pub patch: &'a [u8],
    pub patch_file_off: usize,
    pub entry_mtime_off: usize,
    pub incremental: bool,
}

/// Absolute locations of the fields updated together for one cached input.
/// A path rename is a separate operation.
#[derive(Clone, Copy)]
pub struct NoteFields(std::num::NonZeroUsize);
impl TryFrom<&bald_input_cache_notes::CacheNoteView<'_>> for NoteFields {
    type Error = &'static str;
    fn try_from(note: &bald_input_cache_notes::CacheNoteView<'_>) -> Result<Self, Self::Error> {
        // A note starts with the path length and stamp, then three u64s.
        // Check the geometry even for caller-constructed views. In particular
        // the stamp is addressed relative to mtime, twelve bytes before it.
        let size = note.size_field_offset;
        if size < 8
            || size.checked_add(24) != Some(note.path_field_offset)
            || note.mtime_field_offset != size + 8
            || note.content_hash_field_offset != size + 16
        {
            return Err("invalid note field offsets");
        }
        // Keep only the base. The checked record end bounds both derived offsets.
        Ok(Self(std::num::NonZeroUsize::new(size).ok_or("invalid note size offset")?))
    }
}
impl NoteFields {
    /// Absolute start of a note record, including the path length and stamp.
    /// Bound the complete header so all three fields can be addressed directly.
    pub fn at_record(start: usize) -> Option<Self> {
        start.checked_add(32)?;
        Some(Self(std::num::NonZeroUsize::new(start + 8)?))
    }
    pub fn size(self) -> usize {
        self.0.get()
    }
    pub fn mtime(self) -> usize {
        self.size() + 8
    }
    pub fn hash(self) -> usize {
        self.size() + 16
    }
}

pub struct PatchCandidate<'a> {
    /// Path stored in the cache, used to locate its patch fingerprint.
    pub cache_path: &'a str,
    /// Path from this invocation, used for stat/read/output patching.
    pub path: &'a str,
    pub renamed: bool,
    pub size: u64,
    pub mtime_ns: u64,
    pub chash: u64,
    pub fields: NoteFields,
    pub path_field_off: usize,
}

/// A bounded rejection hint; accepted proofs keep their original hash order.
pub fn rejects_ordinary_resize(loaded: &bald_input_cache_format::Loaded<'_>, path: &str, data: &[u8]) -> bool {
    rejects_ordinary_geometry(loaded, path, data)
}

/// Refusal-only geometry check; callers bound their own input scan.
pub fn rejects_ordinary_geometry(loaded: &bald_input_cache_format::Loaded<'_>, path: &str, data: &[u8]) -> bool {
    if loaded.incremental || data.get(..6) != Some(b"\x7fELF\x02\x01") {
        return false;
    }
    let Ok(view) = bald_elf64_view::Elf64View::parse(data) else {
        return false;
    };
    if view.machine() != bald_elf_types::EM_X86_64 || view.section_count() > 64 {
        return false;
    }
    let Some(entry) = loaded.index.get(path.as_bytes()).filter(|entry| entry.unchecked_patch().len() <= 1024) else {
        return false;
    };
    let Some(old) = decode_patch_blob(entry.patch()) else {
        return false;
    };
    if old.arch != Arch::X86_64 || old.sechash.len() != view.section_count() {
        return false;
    }
    old.jobs.keys().any(|&section| {
        matches!(old.check(section), SectionCheck::Hashed | SectionCheck::Output)
            && view.section(section.index()).is_some_and(|current| {
                current.section_type() != bald_elf_types::SHT_NOBITS
                    && old.sizes.get(section.index()).is_some_and(|&size| current.size() != u64::from(size))
            })
    })
}
