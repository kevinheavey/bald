use anyhow::{Context, Result, bail};
use bald_elf_abi::{Shdr, Sym};
use bald_elf_types::{SHN_LORESERVE, SHN_UNDEF, SHN_XINDEX, SHT_NOBITS, SHT_NULL};
use bald_error::implementation::{anyhow_context_message as context_error, integer_context as integer};
use bald_input_name::{NameHashKeys, c_str, c_str_hash2};
use bald_input_relocations::lazy::{LazyRelocations, ScratchRelocations};
use bald_input_storage::LinkStorage;
use bald_reloc_records::Relocations;
use bald_section_class::SectionClass;
// Keep these foundational IDs defined at their call site. Nearly every ELF
// hot path inlines their accessors, and an exported macro gives those methods
// definition-site spans in another crate, perturbing PGO identity across the
// linker despite identical IR. The API matches `bald-id`; the local macro's
// only specialization is the bytemuck contract used by cached ELF records.
macro_rules! index_type {
    ($name:ident, $description:literal) => {
        #[doc = $description]
        #[repr(transparent)]
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, bytemuck::Pod, bytemuck::Zeroable)]
        pub struct $name(u32);
        impl $name {
            #[inline]
            pub const fn from_u32(value: u32) -> Self {
                Self(value)
            }
            #[inline]
            pub fn try_from_usize(value: usize) -> Option<Self> {
                Some(Self(u32::try_from(value).ok()?))
            }
            #[inline(always)]
            pub const fn from_usize_unchecked(value: usize) -> Self {
                debug_assert!(value <= u32::MAX as usize);
                Self(value as u32)
            }

            #[inline]
            pub const fn get(self) -> u32 {
                self.0
            }

            #[inline]
            pub const fn index(self) -> usize {
                self.0 as usize
            }
        }

        const _: [(); std::mem::size_of::<u32>()] = [(); std::mem::size_of::<$name>()];
    };
}

index_type!(FileId, "Index of a regular input file within one link.");
index_type!(DsoId, "Index of a shared-object input within one link.");
index_type!(SectionId, "Index of a section within one input file.");
index_type!(ComdatGroupId, "Index of a decoded COMDAT group within one input file.");
index_type!(SymbolId, "Index of a symbol within one input file.");
index_type!(RelocationId, "Index of a relocation within one input section.");
index_type!(GlobalId, "Index of a symbol in the resolved global table.");
index_type!(SymbolTableId, "Index of an entry in the output ELF .symtab.");
index_type!(DynamicSymbolId, "Index of a symbol in the output dynamic-symbol table.");

/// A symbol's complete 64-bit link-time value. Per-symbol flags carry undefined state.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, Eq, PartialEq, bytemuck::Zeroable)]
pub struct SymbolValue(u64);
impl SymbolValue {
    pub const ZERO: Self = Self(0);
    #[inline]
    pub const fn resolved(value: u64) -> Self {
        Self(value)
    }
    #[inline]
    pub const fn get(self, flags: u8) -> Option<u64> {
        if flags & symbol_flags::DEFERRED != 0 { None } else { Some(self.0) }
    }
    #[inline]
    pub const fn resolved_value(self) -> u64 {
        self.0
    }
}

const _: [(); 8] = [(); std::mem::size_of::<SymbolValue>()];

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct InputSymbolId {
    pub file: FileId,
    pub sym: SymbolId,
}

impl InputSymbolId {
    #[inline]
    pub const fn new(file: FileId, sym: SymbolId) -> Self {
        Self { file, sym }
    }

    #[inline]
    pub const fn from_usize_unchecked(file: usize, sym: usize) -> Self {
        Self::new(FileId::from_usize_unchecked(file), SymbolId::from_usize_unchecked(sym))
    }
}

/// `--exclude-libs`: the archives, and the names LTO took from them.
#[derive(Clone, Copy)]
pub struct ExcludedLibraries<'a> {
    pub libraries: &'a [String],
    pub lto: Option<&'a rustc_hash::FxHashSet<Vec<u8>>>,
    pub lld: bool,
}

impl ExcludedLibraries<'_> {
    /// Whether they hide `name`, which `definition` defines in a file.
    pub fn hide(&self, name: &[u8], definition: Option<InputSymbolId>, files: &[FileRef<'_>]) -> bool {
        self.lto.is_some_and(|names| names.contains(name))
            || definition.is_some_and(|symbol| {
                let file = files[symbol.file.index()];
                let archive = file.origin.archive_name_len();
                bald_input_origin::archive_member_is_excluded(file.name, archive, self.libraries, self.lld)
            })
    }
}

const _: [(); std::mem::size_of::<(u32, u32)>()] = [(); std::mem::size_of::<InputSymbolId>()];

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct InputSectionId {
    file: FileId,
    section: SectionId,
}

impl InputSectionId {
    #[inline]
    pub const fn new(file: FileId, section: SectionId) -> Self {
        Self { file, section }
    }

    #[inline]
    pub const fn from_u32(file: u32, section: u32) -> Self {
        Self::new(FileId::from_u32(file), SectionId::from_u32(section))
    }

    #[inline]
    pub const fn from_usize_unchecked(file: usize, section: usize) -> Self {
        Self::new(FileId::from_usize_unchecked(file), SectionId::from_usize_unchecked(section))
    }

    #[inline]
    pub const fn file(self) -> FileId {
        self.file
    }

    #[inline]
    pub const fn section(self) -> SectionId {
        self.section
    }
}

const _: [(); std::mem::size_of::<(u32, u32)>()] = [(); std::mem::size_of::<InputSectionId>()];

/// A validated ELF `SHT_GROUP` record.
#[derive(Clone, Copy)]
pub struct GroupContent<'link> {
    pub flags: u32,
    pub members: &'link [SectionId],
}

/// A relocation within one input file. The outer per-file table carries the
/// file identity, keeping this hot scan result at two words.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SectionRelocationId {
    section: SectionId,
    relocation: RelocationId,
}

impl SectionRelocationId {
    #[inline]
    const fn new(section: SectionId, relocation: RelocationId) -> Self {
        Self { section, relocation }
    }

    #[inline]
    pub const fn from_usize_unchecked(section: usize, relocation: usize) -> Self {
        Self::new(SectionId::from_usize_unchecked(section), RelocationId::from_usize_unchecked(relocation))
    }

    #[inline]
    pub const fn section(self) -> SectionId {
        self.section
    }

    #[inline]
    pub const fn relocation(self) -> RelocationId {
        self.relocation
    }
}

const _: [(); std::mem::size_of::<(u32, u32)>()] = [(); std::mem::size_of::<SectionRelocationId>()];

/// One identical-code-fold decision: `removed` is discarded and all of its
/// references are redirected to `representative`.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SectionFold {
    removed: InputSectionId,
    representative: InputSectionId,
}

impl SectionFold {
    #[inline]
    pub const fn new(removed: InputSectionId, representative: InputSectionId) -> Self {
        Self { removed, representative }
    }

    #[inline]
    pub const fn removed(self) -> InputSectionId {
        self.removed
    }

    #[inline]
    pub const fn representative(self) -> InputSectionId {
        self.representative
    }
}

const _: [(); std::mem::size_of::<((u32, u32), (u32, u32))>()] = [(); std::mem::size_of::<SectionFold>()];

pub type ArchiveMetadata<'link> = bald_input_facts::member::ArchiveMetadata<'link>;
pub type GsymMeta = bald_input_facts::member::GsymMeta;

/// Shared width of the name-route partitions used by resolution and COMDAT.
pub const NAME_SHARDS: usize = 16;
pub static COMDAT_OFFSETS_ZERO: [u32; NAME_SHARDS + 1] = [0; NAME_SHARDS + 1];

/// Parse-time section group, shared by COMDAT selection and group liveness.
#[derive(Clone, Copy, Default)]
pub struct ComdatGroup<'link> {
    pub confirm: u64,
    pub members: &'link [SectionId],
    pub sig_len: u32,
    pub shard: u8,
    pub comdat: bool,
}

impl ComdatGroup<'_> {
    #[inline]
    pub const fn shard_index(self) -> usize {
        self.shard as usize
    }
}

const _: [(); 32] = [(); std::mem::size_of::<ComdatGroup<'static>>()];

/// A `comdat_bytes` entry its consumer must recompute from the headers.
pub const COMDAT_BYTES_UNKNOWN: u32 = u32::MAX;

/// Cached section-name length: zero leaves the name to the cold bounded
/// scanner, and a known length is stored as `length + 1`, so the table stays
/// four bytes per section without borrowing a valid length as a marker.
#[repr(transparent)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
pub struct SectionNameLength(u32);

impl SectionNameLength {
    pub const LAZY: Self = Self(0);

    /// Constructs a length derived from a string table whose total size was
    /// accepted by the compact-name phase-entry check.
    #[inline(always)]
    pub fn from_validated_length(length: usize) -> Self {
        debug_assert!(length < u32::MAX as usize);
        Self(length as u32 + 1)
    }

    #[inline]
    pub const fn get(self) -> Option<usize> {
        if self.0 == 0 { None } else { Some((self.0 - 1) as usize) }
    }
}

const _: [(); 4] = [(); std::mem::size_of::<SectionNameLength>()];

pub type LazyKind = bald_input_facts::member::LazyKind;
pub type LazySym<'link> = bald_input_facts::member::LazySym<'link>;
pub type LazyRows<'link> = bald_input_facts::member::LazyRows<'link>;
pub type LazyRowSource<'link> = bald_input_facts::member::LazyRowSource<'link>;
pub type MemberSymbols<'link> = bald_input_facts::member::MemberSymbols<'link>;

/// A parsed object, shared by reference for the rest of the link. Objects
/// live in the arena where they were parsed; the dense per-file tables all
/// hold these two-word borrows, so nothing ever moves a parsed object again.
pub type FileRef<'link> = &'link ObjectFile<'link>;

/// Stable identity of one pending warm-relink cache record.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct CacheRecordId(std::num::NonZeroU32);

impl CacheRecordId {
    #[inline]
    pub fn from_index(index: usize) -> Option<Self> {
        let encoded = u32::try_from(index).ok()?.checked_add(1)?;
        Some(Self(std::num::NonZeroU32::new(encoded)?))
    }

    #[inline]
    pub fn index(self) -> usize {
        (self.0.get() - 1) as usize
    }
}

const _: [(); 4] = [(); std::mem::size_of::<Option<CacheRecordId>>()];

/// A DWARF32 unwind section with one common descriptor, one relocation to a
/// local symbol per FDE, and nonempty four-byte PC-relative ranges. Relocation
/// addends cancel the symbol values, so every initial PC names a section start.
pub struct LocalFrames<'link> {
    pub bounds: (u32, u64),
    pub cie: u32,
    pub kind: u32,
    /// One target section and exclusive record end per relocation, in order.
    pub rows: &'link [(u32, u32)],
    headers: &'link [Shdr],
    section: usize,
    pub data: &'link [u8],
    symbols: &'link [Sym],
    first_global: usize,
    relas: Relocations<'link>,
}
impl<'link> LocalFrames<'link> {
    /// Cloning an object and replacing its relocations or changing the
    /// local/global split invalidates the local-symbol guarantee.
    pub fn all_local(&self, section: usize, relas: &Relocations<'_>, first_global: usize) -> bool {
        self.section == section && self.relas.same_storage(*relas) && first_global == self.first_global
    }

    /// Store the checked FDE rows with the input tables they describe.
    pub fn record(
        obj: &ObjectFile<'link>,
        section: usize,
        data: &'link [u8],
        kind: u32,
        cie: u32,
        bounds: (u32, u64),
        rows: &[(u32, u32)],
    ) -> &'link Self {
        obj.storage.with_arena(|arena| {
            let rows = arena.copy_slice(rows);
            &*arena.boxed_no_drop(Self {
                cie,
                bounds,
                kind,
                rows,
                section,
                data,
                symbols: obj.symbols,
                first_global: obj.first_global,
                relas: obj.relas.get(section),
                headers: obj.sections,
            })
        })
    }
}
/// A parsed relocatable object file. All slices point into link-owned storage.
#[derive(Clone)]
pub struct ObjectFile<'link> {
    /// Display name (path, or "archive(member)").
    pub name: &'link str,
    /// Direct identity of this object's pending cache record. Selected ELF
    /// archive members receive a record after extraction finishes.
    pub cache_record: Option<CacheRecordId>,
    pub data: &'link [u8],
    /// Target machine of this object (EM_X86_64 / EM_AARCH64 / EM_RISCV).
    pub e_machine: u16,
    /// The object arrived as ELFCLASS32 (and was widened): with `e_machine`,
    /// what tells riscv32 from riscv64.
    pub elf32: bool,
    /// The object arrived big-endian (and its tables were byte-swapped):
    /// its section contents are in that order.
    pub big_endian: bool,
    /// Processor-specific ELF header flags (riscv64: float-ABI + RVC bits).
    pub e_flags: u32,
    /// Archive source identity independent of display-name punctuation.
    pub origin: bald_input_origin::Origin,
    /// GNU ABI and warning facts packed into one byte.
    pub name_flags: bald_section_class::features::NameFlags,
    /// Parse-time summary of legacy COMDAT, split-stack, exclusion,
    /// call-graph-profile and GNU stack markers; final-link checks skip
    /// objects without the relevant sections without a second header walk.
    pub section_features: bald_section_class::features::SectionFeatures,
    /// Internally allocated COMMON storage: owning input index plus one.
    pub common_storage: Option<std::num::NonZeroU32>,
    /// Whether this object carries `SHT_LLVM_DEPENDENT_LIBRARIES` — a list
    /// of libraries it asks the link to add. bald does not add them, and
    /// says so; finding out costs one more section type in the header walk.
    pub has_deplibs: bool,
    /// The first section of type 0x70000003, which on AArch64 holds the
    /// build attributes GCC 16 records branch protection in; found in the
    /// same header walk, so the property merge need not repeat it.
    pub attributes_section: Option<std::num::NonZeroU32>,
    pub sections: &'link [Shdr],
    pub shstrtab: &'link [u8],
    pub symbols: &'link [Sym],
    pub strtab: &'link [u8],
    /// SHT_SYMTAB_SHNDX extended section indices, parallel to `symbols`
    /// (empty in the overwhelmingly common sub-64k-section case). Consult
    /// through `sym_shndx`, never directly.
    pub shndx_ext: &'link [u32],
    /// Index of the first global symbol in `symbols` (sh_info of .symtab).
    pub first_global: usize,
    /// The common single-CIE run, when all FDEs use local section starts.
    pub local_frames: Option<&'link LocalFrames<'link>>,
    /// For each section index, the relocations targeting it (empty if none).
    pub relas: bald_input_relocations::RelaTables<'link>,
    /// Non-allocated sections' CREL tables, decoded on first use (sorted by
    /// target section; their `relas` slots are empty).
    pub lazy_relas: &'link [LazyRelocations<'link>],
    /// Storage that receives lazily decoded relocation tables.
    pub storage: &'link LinkStorage,
    /// Relocations in allocated or ungrouped-note graph sources.
    pub alloc_rela_count: usize,
    /// COMDAT groups decoded at parse.
    pub comdat_groups: &'link [ComdatGroup<'link>],
    /// Stable group indices partitioned by `ComdatGroup::shard`.
    pub comdat_order: &'link [ComdatGroupId],
    pub comdat_offsets: &'link [u32; NAME_SHARDS + 1],
    /// Per `comdat_groups` entry, the copied bytes (`sec_class` copied
    /// sections' `sh_size`) of its members, summed while parse had the
    /// headers in cache. `COMDAT_BYTES_UNKNOWN` throughout a file whose
    /// groups share a member or whose sums overflow; empty without groups.
    pub comdat_bytes: &'link [u32],
    /// (name length, deterministic route, keyed hash) per global symbol
    /// (`symbols[first_global..]`). See `sym_name_hashed2_at`.
    pub gsym_meta: &'link [GsymMeta],
    /// Section name length per section index. `section_name` rebuilds the
    /// slice from `shstrtab + sh_name` and this length.
    pub sec_name_lens: &'link [SectionNameLength],
    /// Per-section `SectionClass`, parallel to `sections`.
    pub sec_class: &'link [SectionClass],
    /// Total size of the `SectionClass::copied` sections.
    pub copied_bytes: u64,
    /// Each section's `sh_size`, recorded where parsing walked the headers.
    pub section_sizes: bald_input_facts::section_sizes::SectionSizes<'link>,
    /// The `SHF_MERGE` part of `copied_bytes`, which deduplication shrinks.
    pub merge_bytes: u64,
    /// Some name in the string table may carry a symbol version (`@`); a
    /// conservative superset of the globals, from one scan of the table.
    pub versioned_globals: bool,
    /// IFUNC presence and offsets that may escape a small image's GOT reach.
    pub symbol_features: bald_input_facts::symbol_features::SymbolFeatures,
    /// Some named symbol is defined in an allocated SHF_MERGE section.
    pub has_merge_symbol: bool,
    /// Some section has SHF_LINK_ORDER, including non-allocated metadata.
    pub may_have_link_order: bool,
    /// Some allocated section has an OS- or processor-unknown type
    /// (`sh_type >= 0x8000_0000`), which LLD rejects even when discarded.
    /// Without one, checks may skip discarded headers unread.
    pub unknown_alloc_type: bool,
    /// Some non-allocated section has relocations (debug information,
    /// metadata): passes over the symbols such sections name skip the rest.
    pub nonalloc_relocations: bool,
    /// The SHF_LINK_ORDER sections, in index order: link-order passes visit
    /// only these instead of every (cold) header.
    pub link_order_sections: &'link [u32],
    /// Per global symbol, a defined one's version-script class code from
    /// the storage's name classifier (0 unknown); empty without one.
    pub version_codes: &'link [u32],
    /// Per section, its placement hint from the storage's section hinter
    /// (`bald_section_hints`, 0 none); empty without one.
    pub place_hints: &'link [u32],
    /// Logical geometry and contents of compressed or edited sections.
    /// Relocation offsets refer to the uncompressed view.
    pub decompressed: Option<&'link bald_input_decompress::sections::Overrides<'link>>,
}

#[inline]
fn name_at(strtab: &[u8], offset: u32) -> &[u8] {
    strtab.get(offset as usize..).unwrap_or(&[])
}

pub fn aligned_slice<'link, T: bytemuck::Pod>(
    storage: &'link LinkStorage,
    data: &'link [u8],
    offset: u64,
    count: usize,
    what: &str,
) -> Result<&'link [T]> {
    let offset = usize::try_from(offset).map_err(|e| integer(e, "file offset is too large"))?;
    let Some(end) = bald_binary_read::array_end(data, offset, count, std::mem::size_of::<T>()) else {
        bail!(
            "{what} out of bounds (offset {offset}, count {count}, entry size {}, file size {})",
            std::mem::size_of::<T>(),
            data.len()
        );
    };
    let bytes = &data[offset..end];
    match bytemuck::try_cast_slice(bytes) {
        Ok(s) => Ok(s),
        // Misaligned: copy this range into an aligned buffer and cast that.
        Err(_) => Ok(bytemuck::cast_slice(storage.aligned_copy(bytes))),
    }
}

/// Split at the first `@@`. Earlier single `@` bytes are part of the base name.
#[inline]
pub fn split_default_version(name: &[u8]) -> Option<(&[u8], &[u8])> {
    let mut from = 0;
    while let Some(at) = bald_byte_search::find(b'@', &name[from..]) {
        let at = from + at;
        if name.get(at + 1) == Some(&b'@') {
            return Some((&name[..at], &name[at + 2..]));
        }
        from = at + 1;
    }
    None
}

#[inline]
pub fn is_eh_frame_section(name: &[u8]) -> bool {
    bald_section_class::is_eh_frame(name, false)
}

/// The bytes that a file has for a section (none for SHT_NOBITS).
///
/// No offset/size validation here: the parser's section walk already
/// proved every non-NULL, non-NOBITS section's `sh_offset + sh_size`
/// range lies within the file, and this runs several times per section
/// over a link.
#[inline(always)]
fn stored<'link>(data: &'link [u8], shdr: &Shdr) -> &'link [u8] {
    if matches!(shdr.sh_type, SHT_NOBITS | SHT_NULL) {
        return &[];
    }
    let start = shdr.sh_offset as usize;
    &data[start..start + shdr.sh_size as usize]
}

impl<'link> ObjectFile<'link> {
    /// Keep the archive prefix length paired with this object's own name.
    #[inline]
    pub fn source(&self) -> bald_input_origin::Source<'link> {
        self.origin.source(self.name)
    }

    /// Effective section index of symbol `i`: st_shndx, or its
    /// SHT_SYMTAB_SHNDX entry when st_shndx is SHN_XINDEX (>64k-section
    /// objects). Parse bounds-checked every XINDEX entry against the
    /// section count, so for defined symbols the result always indexes
    /// `sections`/placements. Reserved indices (ABS/COMMON/UNDEF) pass
    /// through unchanged, widened to u32.
    #[inline]
    pub fn sym_shndx(&self, i: usize) -> u32 {
        let raw = self.symbols[i].st_shndx;
        if raw == SHN_XINDEX { self.shndx_ext[i] } else { raw as u32 }
    }

    /// The section symbol `i` is defined in, or None when it has no real
    /// section (UNDEF, ABS, COMMON, other reserved indices).
    #[inline]
    pub fn sym_real_section(&self, i: usize) -> Option<SectionId> {
        let raw = self.symbols[i].st_shndx;
        if raw != SHN_UNDEF && raw < SHN_LORESERVE {
            Some(SectionId::from_u32(raw as u32))
        } else if raw == SHN_XINDEX {
            Some(SectionId::from_u32(self.shndx_ext[i]))
        } else {
            None
        }
    }

    /// Section name, served from the parse-time per-section cache when
    /// `shdr` is one of this file's headers (recovered by pointer offset —
    /// every hot caller passes `&self.sections[i]`). A synthetic Shdr from
    /// anywhere else falls back to the strtab scan.
    #[inline]
    pub fn section_name(&self, shdr: &Shdr) -> &'link [u8] {
        let off = (shdr as *const Shdr as usize).wrapping_sub(self.sections.as_ptr() as usize);
        let idx = off / std::mem::size_of::<Shdr>();
        if off.is_multiple_of(std::mem::size_of::<Shdr>()) && idx < self.sec_name_lens.len() {
            return self.name_with(shdr.sh_name, self.sec_name_lens[idx]);
        }
        c_str(self.shstrtab, shdr.sh_name)
    }

    /// As [`Self::section_name`], for the header at `index`.
    #[inline]
    pub fn section_name_at(&self, index: usize) -> &'link [u8] {
        let start = self.sections[index].sh_name;
        if index < self.sec_name_lens.len() {
            self.name_with(start, self.sec_name_lens[index])
        } else {
            c_str(self.shstrtab, start)
        }
    }

    #[inline]
    fn name_with(&self, start: u32, length: SectionNameLength) -> &'link [u8] {
        let from = start as usize;
        // In bounds by construction for an eagerly measured length. A
        // lazy entry deliberately takes the cold bounded fallback below.
        if let Some(len) = length.get()
            && let Some(end) = from.checked_add(len)
            && end <= self.shstrtab.len()
        {
            &self.shstrtab[from..end]
        } else {
            c_str(self.shstrtab, start)
        }
    }

    /// An untyped label in a TLS section denotes TLS, too. Undefined
    /// references have no section, so only an explicit STT_TLS counts.
    #[inline]
    pub fn symbol_is_tls(&self, index: usize) -> bool {
        use bald_elf_types::{SHF_TLS, STT_NOTYPE, STT_TLS};
        match self.symbols[index].sym_type() {
            STT_TLS => true,
            STT_NOTYPE => self
                .sym_real_section(index)
                .is_some_and(|section| self.sections[section.index()].sh_flags & SHF_TLS != 0),
            _ => false,
        }
    }

    /// Use the same ELF driver policy as the parse-time GC classification.
    #[inline]
    pub fn is_eh_frame(&self, name: &[u8]) -> bool {
        bald_section_class::is_eh_frame(name, self.storage.lld_input_validation())
    }

    /// The two partial-link deletion passes handle different records in these sections.
    #[inline]
    pub fn eh_frame_sections(&self) -> impl Iterator<Item = usize> {
        self.sections
            .iter()
            .enumerate()
            .filter_map(|(index, header)| self.is_eh_frame(self.section_name(header)).then_some(index))
    }

    #[inline]
    pub fn sym_name(&self, sym: &Sym) -> &'link [u8] {
        c_str(self.strtab, sym.st_name)
    }

    /// A definition of `foo@@V` also supplies plain `foo` during archive
    /// extraction. Undefined and COMMON symbols cannot supply such an alias.
    #[inline]
    pub fn default_version_definitions(&self) -> impl Iterator<Item = (&'link [u8], &'link Sym)> {
        self.symbols[self.first_global.min(self.symbols.len())..].iter().filter_map(|symbol| {
            if symbol.is_undef() || symbol.is_common() {
                return None;
            }
            let (base, _) = split_default_version(self.sym_name(symbol))?;
            Some((base, symbol))
        })
    }

    /// Global symbol `sym_idx`'s name, measured by parse when it could be.
    #[inline]
    pub fn global_name(&self, sym_idx: usize) -> &'link [u8] {
        let sym = &self.symbols[sym_idx];
        match sym_idx.checked_sub(self.first_global).and_then(|global| self.gsym_meta.get(global)) {
            Some(meta) => {
                let start = sym.st_name as usize;
                let name = self.strtab.get(start..start + meta.len as usize).unwrap_or(b"");
                debug_assert_eq!(name, self.sym_name(sym));
                name
            }
            None => self.sym_name(sym),
        }
    }

    /// Symbol `si`'s name for diagnostics. A section symbol has none of its
    /// own; GNU ld names it by its section (`.rodata.str1.8`).
    #[cold]
    pub fn sym_display_name(&self, si: usize) -> std::borrow::Cow<'link, str> {
        let name = self.sym_name(&self.symbols[si]);
        let section = self.sym_real_section(si).and_then(|s| self.sections.get(s.index()));
        String::from_utf8_lossy(match section {
            Some(section) if name.is_empty() => self.section_name(section),
            _ => name,
        })
    }

    /// Unbounded string-table tail for cheap empty/prefix rejection. Callers
    /// must use `sym_name` before retaining the complete symbol name.
    #[inline]
    pub fn sym_name_tail(&self, sym: &Sym) -> &'link [u8] {
        name_at(self.strtab, sym.st_name)
    }

    /// The per-global name metadata, indexed from `first_global`.
    /// Shorter than the global count (or empty) when the parse could not
    /// build it — callers must handle a short slice.
    #[inline]
    pub fn gsym_meta_all(&self) -> &'link [GsymMeta] {
        self.gsym_meta
    }

    /// Name + routing sample + keyed identity hash (see `name_confirm`).
    #[inline(always)]
    pub fn sym_name_hashed2_at(&self, name_hash_keys: &NameHashKeys, sym_idx: usize) -> (&'link [u8], u64, u64) {
        if sym_idx >= self.first_global
            && let Some(&GsymMeta { len, h, c, .. }) = self.gsym_meta.get(sym_idx - self.first_global)
        {
            let start = self.symbols[sym_idx].st_name as usize;
            if start < self.strtab.len() {
                return (&self.strtab[start..start + len as usize], h, c);
            }
            return (b"", h, c);
        }
        c_str_hash2(name_hash_keys, self.strtab, self.symbols[sym_idx].st_name)
    }

    /// Prefetch hint for section `idx`'s header. A 64-byte header off its
    /// line's start ends in the line where the next header starts, so both
    /// are fetched.
    #[inline]
    pub fn prefetch_section_header(&self, idx: usize) {
        for shdr in self.sections.get(idx..).unwrap_or_default().iter().take(2) {
            bald_parallel_write::prefetch_read(shdr);
        }
    }

    /// File contents of section `idx` (empty for SHT_NOBITS; compressed
    /// sections yield their decompressed content).
    #[inline]
    pub fn section_bytes(&self, idx: usize) -> Result<&'link [u8]> {
        // Most objects have no SHF_COMPRESSED sections; skip the map lookup.
        if let Some(m) = self.decompressed
            && let Some(bytes) = m.bytes(idx as u32)
        {
            return bytes.with_context(|| {
                let name = self.section_name(&self.sections[idx]);
                format!("{}: cannot decompress section {}", self.name, String::from_utf8_lossy(name))
            });
        }
        let Some(shdr) = self.sections.get(idx) else {
            bail!("{}: section index {idx} out of range", self.name);
        };
        Ok(stored(self.data, shdr))
    }

    /// Output-relevant (size, alignment) of section `idx`: the decompressed
    /// geometry for SHF_COMPRESSED sections, the header's otherwise.
    #[inline]
    pub fn section_geometry(&self, idx: usize) -> (u64, u64) {
        if let Some(m) = self.decompressed
            && let Some(geometry) = m.geometry(idx as u32)
        {
            return geometry;
        }
        let shdr = &self.sections[idx];
        (shdr.sh_size, shdr.sh_addralign.max(1))
    }

    pub fn group_content(&self, storage: &'link LinkStorage, idx: usize) -> Result<GroupContent<'link>> {
        let shdr = &self.sections[idx];
        let count = (shdr.sh_size / 4) as usize;
        let content = aligned_slice::<u32>(storage, self.data, shdr.sh_offset, count, "section group")
            .map_err(|e| context_error(e, format!("{}: bad section group", self.name)))?;
        let (&flags, members) = content.split_first().with_context(|| format!("{}: empty section group", self.name))?;
        if let Some(member) =
            members.iter().copied().find(|&member| member.wrapping_sub(1) as usize >= self.sections.len() - 1)
        {
            bail!("{}: section group references missing section {member}", self.name);
        }
        Ok(GroupContent { flags, members: bytemuck::cast_slice(members) })
    }

    /// The bytes, local definitions and relocation rows must still match. A
    /// clone that edits a section can always take the regular parsing path.
    pub fn frame_run(&self, section: usize, data: &[u8], relas: &Relocations<'_>) -> Option<&'link LocalFrames<'link>> {
        let run = self.local_frames?;
        (run.all_local(section, relas, self.first_global)
            && std::ptr::eq(run.data, data)
            && std::ptr::eq(run.symbols, self.symbols)
            && std::ptr::eq(run.headers, self.sections)
            && matches!(
                (self.e_machine, run.kind),
                (bald_elf_types::EM_X86_64, bald_elf_types::R_X86_64_PC32)
                    | (bald_elf_types::EM_AARCH64, bald_elf_types::R_AARCH64_PREL32)
            )
            && !self.big_endian
            && !self.elf32)
            .then_some(run)
    }

    /// Relocations targeting section `idx`, if any.
    /// A non-allocated section's CREL table is decoded and kept on first use.
    pub fn relas_for(&self, idx: usize) -> Result<Relocations<'link>> {
        match self.lazy_relas_for(idx) {
            Some(lazy) => {
                lazy.decoded().copied().map_err(|e| context_error(e, format!("{}: section {idx}", self.name)))
            }
            None => Ok(self.relas.get(idx)),
        }
    }

    /// Relocations for one pass over section `idx`: a lazily decoded table
    /// uses this thread's scratch buffer instead of being retained.
    pub fn relas_scratch(&self, idx: usize) -> Result<ScratchRelocations<'link>> {
        match self.lazy_relas_for(idx) {
            Some(lazy) => lazy.scratch().map_err(|e| context_error(e, format!("{}: section {idx}", self.name))),
            None => Ok(ScratchRelocations::Kept(self.relas.get(idx))),
        }
    }

    /// Number of relocations targeting section `idx`, without decoding.
    pub fn relocation_count(&self, idx: usize) -> usize {
        match self.lazy_relas_for(idx) {
            Some(lazy) => lazy.count(),
            None => self.relas.get(idx).len(),
        }
    }

    #[inline]
    fn lazy_relas_for(&self, idx: usize) -> Option<&'link LazyRelocations<'link>> {
        if self.lazy_relas.is_empty() || !self.relas.get(idx).is_empty() {
            return None;
        }
        let index = self.lazy_relas.binary_search_by_key(&idx, |table| table.target() as usize).ok()?;
        Some(&self.lazy_relas[index])
    }
}

/// An input file: eagerly parsed object, an archive member that stays a
/// cheap symbol summary until the reachability fixpoint extracts it, or a
/// shared object contributing runtime-bound definitions.
pub enum LoadedFile<'link> {
    Eager(FileRef<'link>),
    Lazy(&'link MemberUnit<'link>),
    // Only actual DSOs pay for this allocation. Keeping their metadata out of
    // line avoids widening every ordinary object and archive-member record.
    Dso(Box<bald_dynamic::SharedObject<'link>>),
}
const _: [(); 2 * std::mem::size_of::<usize>()] = [(); std::mem::size_of::<LoadedFile<'static>>()];
#[cfg(target_pointer_width = "64")]
const _: [(); 464] = [(); std::mem::size_of::<ObjectFile<'static>>()];

/// An input unit produced by path expansion. Only LTO candidates stay raw,
/// because a linker plugin must consume their bits.
#[derive(Clone)]
pub enum RawInput<'link> {
    /// A regular relocatable object (or --whole-archive member), fully
    /// parsed.
    Object(FileRef<'link>),
    /// Possible LTO input: raw bitcode, or an ELF object carrying
    /// `.gnu.lto_*` sections. Left unparsed for the plugin claim pass.
    Lto(&'link LtoUnit<'link>),
    /// An archive member with its extraction-fixpoint symbol summary.
    Member(&'link MemberUnit<'link>),
    Dso(Box<bald_dynamic::SharedObject<'link>>),
}
impl RawInput<'_> {
    /// A plain input can anchor the placement of GNU LTO plugin output.
    #[inline]
    pub fn is_plain_input(&self) -> bool {
        match self {
            Self::Object(object) => object.origin.archive_name_len() == 0,
            Self::Lto(unit) => !unit.lazy && unit.archive_name_len == 0,
            Self::Member(_) => false,
            Self::Dso(_) => true,
        }
    }
}
// All raw variants carry one pointer. Catch metadata growth that would make
// archive collection and flattening copy a large payload for every member.
const _: [(); 2 * std::mem::size_of::<usize>()] = [(); std::mem::size_of::<RawInput<'static>>()];

/// Expanded inputs plus the object-like byte volume observed while flattening.
pub struct ExpandedInputs<'link> {
    /// Expanded-unit offset for each original command-line input.
    pub input_positions: Vec<u32>,
    pub units: Vec<RawInput<'link>>,
    pub object_bytes: u64,
    /// Input files that turned out to be linker scripts, in link order.
    pub scripts: Vec<bald_input_script::ImplicitScript>,
}

/// Payload of `RawInput::Lto`, arena-boxed so the enum stays two words.
pub struct LtoUnit<'link> {
    pub grouped: std::sync::atomic::AtomicBool,
    pub name: &'link str,
    pub archive_name_len: u32,
    /// Physical member-header position, separate from its diagnostic path.
    pub archive_offset: Option<std::num::NonZeroU64>,
    /// The input's place in the archive scan, as `Origin::rank`.
    pub rank: u32,
    /// Modeled native-member rescans retain their late reference boundary.
    pub read_until: u32,
    pub data: &'link [u8],
    /// GCC or LLVM reachability summary; unreadable tables offer every member to the plugin.
    pub syms: Option<&'link [LazySym<'link>]>,
    pub meta: &'link [GsymMeta],
    /// An archive member outside --whole-archive, which — if no plugin
    /// claims it — joins the extraction fixpoint like any member.
    pub lazy: bool,
    /// The ELF section scan found native payload preserved by GNU `-r`.
    pub has_object_only: bool,
}

pub mod member_target;

/// Payload of `RawInput::Member`, arena-boxed for the same reason.
pub struct MemberUnit<'link> {
    pub grouped: std::sync::atomic::AtomicBool,
    /// The archive scan saw SHT_LLVM_DEPENDENT_LIBRARIES.
    pub has_deplibs: bool,
    pub name: &'link str,
    pub archive_name_len: u32,
    /// The archive's place in the archive scan, as `Origin::rank`.
    pub rank: u32,
    /// The last rank at which the archive is read: a repeat of it on the
    /// command line, which input dedup may drop, raises it.
    pub read_until: std::sync::atomic::AtomicU32,
    pub data: &'link [u8],
    pub symbols: MemberSymbols<'link>,
}

/// Facts computed with symbol values, reused by relocation consumers.
pub mod symbol_flags {
    /// An undefined/imported global without a bound address in this output.
    pub const UNBOUND_IMPORT: u8 = 64;
    /// Resolved address outside the small positive x86 image envelope. The
    /// GOT reach check scans this existing byte, avoiding another symbol walk.
    pub const WIDE_ADDRESS: u8 = 32;
    pub const SMALL_ADDRESS_LIMIT: u64 = (1 << 31) - (16 << 20);
    pub const MERGE: u8 = 1;
    pub const DISCARDED: u8 = 2;
    /// A diagnosed local discarded reference explicitly permitted by --noinhibit-exec.
    pub const RECOVER_DISCARDED: u8 = 16;
    pub const DEFERRED: u8 = 8;
    /// The object's symbol is STT_TLS (a defined local, or a global): lld
    /// takes such a symbol's value in the TLS segment, not its address.
    pub const TLS: u8 = 4;
}

#[cfg(target_pointer_width = "64")]
const _: [(); 80] = [(); std::mem::size_of::<MemberUnit<'static>>()];
#[cfg(target_pointer_width = "64")]
const _: [(); 88] = [(); std::mem::size_of::<LtoUnit<'static>>()];
