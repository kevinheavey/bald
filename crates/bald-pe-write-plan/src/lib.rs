use bald_binary_read::endian::{ByteOrder, Le};
use bald_error::implementation::integer_context_message as int_context_message;
use bald_pe_guid::{GuidHash, GuidImports};
use bstr::BString;

pub mod image_base;
use bald_pe_names::names;

use bald_pe_import as import;
use bald_pe_write_types::{ExportSymbol, OutputSectionId};

use anyhow::{Context, Result, bail};
use bald_coff::CoffObject;
use bald_coff_archive::{IMPORT_TYPE_CODE, ShortImport};
use bald_coff_types::{IMAGE_FILE_MACHINE_AMD64, IMAGE_SCN_CNT_UNINITIALIZED_DATA};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

pub const SUBSYSTEM_CONSOLE: u16 = 3;
pub const SUBSYSTEM_GUI: u16 = 2;

pub const DEFAULT_EXE_BASE: u64 = 0x1_4000_0000;
const DEFAULT_FILE_ALIGN: u32 = 0x200;
const DEFAULT_SECT_ALIGN: u32 = 0x1000;

// Base-relocation entry types (.reloc).
pub const IMAGE_REL_BASED_ABSOLUTE: u16 = 0;
pub const IMAGE_REL_BASED_HIGHLOW: u16 = 3;
pub const IMAGE_REL_BASED_DIR64: u16 = 10;
/// Empty local-symbol slot; validated PE image RVAs are at most `u32::MAX`.
pub const NO_RVA: u64 = u64::MAX;

#[cfg(test)]
mod def_tests {
    use super::{Def, OutputSectionId};

    #[test]
    fn definition_sources_distinguish_inputs_from_synthetics() {
        let out = OutputSectionId::from_u32(2);
        let input = Def::from_input(10, out, 3, 4);
        assert!(input.is_source(3, 4));
        assert!(!input.is_source(3, 5));
        assert_eq!(input.source_object(), Some(3));

        let synthetic = Def::synthetic(10, out);
        assert!(!synthetic.is_source(3, 4));
        assert_eq!(synthetic.source_object(), None);
        let limit = u32::MAX as usize;
        assert!(!synthetic.is_source(limit, limit));
        let last = Def::from_input(0, out, limit - 1, limit - 1);
        assert_eq!(last.source(), Some((limit - 1, limit - 1)));
        assert_eq!(size_of::<Option<super::InputSource>>(), 8);
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum IcfMode {
    #[default]
    None,
    Safe,
    All,
}

impl IcfMode {
    pub fn enabled(self) -> bool {
        self != Self::None
    }
}

/// An archive's path, imports/bitcode/provider-order digest, and symbol index
/// as (member key, digest of the names it defines), in archive member order.
pub type ArchiveIndex = (String, [u8; 16], Vec<(u64, u64)>);

/// An import a re-placing patch may add: the DLL, the name to import (by
/// ordinal when `None`), the hint or ordinal, and the import library.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ImportSpec {
    pub dll: BString,
    pub name: Option<BString>,
    pub hint: u16,
    pub library: String,
}

/// Names a full link would bind to an import it has not made yet.
#[derive(Clone, Default, Debug, PartialEq, Eq)]
pub struct Importable {
    pub specs: Vec<ImportSpec>,
    /// Sorted (name key, spec index << 1 | 1 for a code thunk, 0 for the
    /// `__imp_` address slot).
    pub names: Vec<(u128, u32)>,
}

/// A packed binding to one import specification. The thunk and cell
/// share a specification, but only the latter owns a loader slot.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(transparent)]
pub struct ImportEntry(u32);

impl ImportEntry {
    #[inline]
    pub fn spec(self) -> u32 {
        self.0 >> 1
    }
    #[inline]
    pub fn is_thunk(self) -> bool {
        self.0 & 1 != 0
    }
    #[inline]
    pub fn cell_spec(self) -> Option<u32> {
        (!self.is_thunk()).then(|| self.spec())
    }
}

impl Importable {
    #[inline]
    pub fn entry(&self, at: usize) -> ImportEntry {
        ImportEntry(self.names[at].1)
    }

    #[inline]
    pub fn entries(&self) -> impl Iterator<Item = (u128, ImportEntry)> + '_ {
        self.names.iter().map(|&(key, word)| (key, ImportEntry(word)))
    }
}

/// What incremental patches record of the input archives: each one's path
/// and selection digest, so a patch can tell whether a rebuilt archive
/// still selects the same members; their indexes by member; and the names
/// a full link would bind to imports.
#[derive(Default)]
pub struct ArchiveRecord {
    /// Proven bare data names and their canonical IAT providers, auto-import links only.
    pub auto_imports: Vec<(u128, u128, Vec<u8>, u32)>,
    pub digests: Vec<(String, [u8; 16])>,
    pub indexes: Vec<ArchiveIndex>,
    pub importable: Importable,
    /// The names the archives' symbol indexes offer.
    pub offers: bald_pe_archive_offers::Offers,
}

/// `PeOptions::incremental_archives`: the background archive record, received once under the lock.
type ArchiveReceiver = bald_par::Mutex<std::sync::mpsc::Receiver<ArchiveRecord>>;

/// Image identity, characteristics and optional header values after driver defaults.
pub struct ImageOptions {
    pub machine: u16,
    pub base: u64,
    pub subsystem: u16,
    pub entry: String,
    /// Build a DLL (`-shared` / `/dll`): IMAGE_FILE_DLL, an export table, and
    /// an optional (possibly empty) entry point.
    pub dll: bool,
    pub dll_name: BString,
    pub fixed: bool,
    pub dynamic_base: bool,
    pub nx_compat: bool,
    pub high_entropy_va: bool,
    pub large_address_aware: bool,
    /// COFF and optional-header characteristics the options add (swap-run,
    /// driver, binding, isolation, Terminal Server and similar bits).
    pub file_characteristics: u16,
    pub dll_characteristics: u16,
    pub file_alignment: u32,
    pub section_alignment: u32,
    pub stack_reserve: u64,
    pub stack_commit: u64,
    pub heap_reserve: u64,
    pub heap_commit: u64,
    pub os_version: (u16, u16),
    pub version: (u16, u16),
    pub subsystem_version: (u16, u16),
}

impl Default for ImageOptions {
    fn default() -> Self {
        Self {
            machine: IMAGE_FILE_MACHINE_AMD64,
            base: DEFAULT_EXE_BASE,
            subsystem: SUBSYSTEM_CONSOLE,
            entry: "mainCRTStartup".into(),
            dll: false,
            dll_name: "a.dll".into(),
            fixed: false,
            dynamic_base: true,
            nx_compat: true,
            high_entropy_va: true,
            large_address_aware: true,
            file_characteristics: 0,
            dll_characteristics: 0,
            file_alignment: DEFAULT_FILE_ALIGN,
            section_alignment: DEFAULT_SECT_ALIGN,
            stack_reserve: 0x10_0000,
            stack_commit: 0x1000,
            heap_reserve: 0x10_0000,
            heap_commit: 0x1000,
            os_version: (6, 0),
            version: (0, 0),
            subsystem_version: (6, 0),
        }
    }
}

#[derive(Default)]
pub struct PeOptions {
    pub image: ImageOptions,
    pub script_sections: Option<bald_script_sections::Sections>,
    /// Full command-line absolute values, in the synthetic object's symbol order.
    /// Empty when every value fits its ordinary COFF record.
    pub command_absolute_values: Vec<u64>,
    pub replan: Option<std::sync::Arc<bald_relink_reuse::Session>>,
    pub auto_import: bool,
    /// `/IGNORE:4217`: no LNK4217 warning for a locally defined import.
    pub ignore_local_imports: bool,
    pub disable_runtime_pseudo_reloc: bool,
    /// LLD permits a lazy or undefined symbol-table entry for its relocator.
    pub runtime_relocator_known: bool,
    pub auto_import_symbols: Vec<Vec<u8>>,
    pub incremental: bool,
    pub incremental_record: bool,
    /// The build is released before the link's deferred jobs run: hand the
    /// recording of the next patch's state to one ([`LinkOutput::recording`]).
    pub defer_incremental_record: bool,
    pub incremental_generation: bald_input_cache_format::Generation,
    /// Objects eligible for changed-object patches, by name: loose inputs and archive members (`archive(member)`).
    pub incremental_inputs: Option<FxHashSet<String>>,
    /// What patches record of the input archives, computed beside the link, received when it records its state.
    pub incremental_archives: Option<ArchiveReceiver>,
    /// Per output section, how many times its default reserve to leave,
    /// grown where patches ran out of room.
    pub incremental_reserve_scales: Vec<(Vec<u8>, u32)>,
    /// Whether small sections get little room (`bald_pe_incr_reserve`).
    pub incremental_small_reserves: bool,
    pub cet_compat: bool,
    /// Extended DLL characteristics besides CET_COMPAT (`/CETCOMPATSTRICT`,
    /// `/HOTPATCHCOMPATIBLE`, ...), written in the debug directory.
    pub ex_dll_characteristics: bald_pe_write_types::characteristics::ExtendedCharacteristics,
    /// `/RELEASE`: write the PE checksum.
    pub checksum: bool,
    /// `/Brepro`: the timestamps are a hash of the image.
    pub repro: bool,
    /// `/FUNCTIONPADMIN`: bytes before each hot-patchable code section.
    pub function_pad_min: u32,
    /// `/DEPENDENTLOADFLAG`: the load configuration's DependentLoadFlags.
    pub dependent_load_flags: Option<std::num::NonZeroU16>,
    /// `/FORCE:UNRESOLVED`: undefined symbols warn and resolve to zero.
    pub force_unresolved: bool,
    /// `/FORCE:MULTIPLE`: duplicate definitions warn; the first wins.
    pub force_multiple: bool,
    /// `/ORDER`: COMDAT leaders laid out first, in this order.
    pub order: Vec<bstr::BString>,
    /// `/NODBGDIRMERGE`: the debug directory in its own `.cvinfo` section.
    pub separate_debug_directory: bool,
    /// `/BUILD-ID`: a CodeView record even without a PDB.
    pub build_id: bald_pe_write_types::BuildId,
    /// GNU ld's: the debug directory in its own `.buildid` section.
    pub gnu_debug_directory: bool,
    /// lld-link's `/DEBUG:DWARF`: a CodeView record of zeros, without a PDB.
    pub debug_record: bool,
    /// lld-link requires a DLL entry point (default `_DllMainCRTStartup`) unless `/NOENTRY`.
    pub require_entry: bool,
    pub no_call_graph_profile_sort: bool,
    pub call_graph_order_file: bool,
    pub call_graph_order: Vec<bald_call_graph_types::NamedCallGraphEdge>,
    pub guard_cf: bool,
    /// x86 /SAFESEH requires compatible objects and a handler table in the load configuration.
    pub safe_seh: bool,
    /// A COFF symbol table at the end of the image, as GNU ld writes one.
    pub coff_symbols: bool,
    /// The image keeps the inputs' DWARF sections, though none may have any.
    pub keep_dwarf: bool,
    /// lld-link's warning for each long section name it writes.
    pub warn_long_section_names: bool,
    /// LLD MinGW: split output names at dots as well as COFF `$` suffixes.
    pub mingw_section_names: bool,
    /// GNU `--disable-long-section-names`: no long section name at all.
    pub short_section_names: Option<bool>,
    /// lld-link's `/STUB`: the DOS program in place of Bald's own.
    pub dos_stub: Option<Vec<u8>>,
    /// lld-link's `/SECTIONLAYOUT`: output section names to place first.
    pub section_layout: Vec<Vec<u8>>,
    /// GNU PE absolute section addresses, converted to RVAs during image layout.
    pub section_starts: Vec<(String, u64)>,
    /// lld-link's duplicate weak definitions: error, or warning under `/FORCE:MULTIPLE`.
    pub duplicate_weak: Option<bool>,
    pub msvc_weak: bool,
    /// MSVC contributions, with the object index for combined code generation.
    pub msvc_ltcg: Option<bald_coff_types::MsvcCodegen<usize>>,
    /// Diagnose an absolute definition conflicting with a section one or, in MSVC links, an earlier common.
    pub strict_absolutes: bool,
    /// GNU `-x`: that table without the inputs' local symbols.
    pub discard_local_symbols: bool,
    /// GNU `--retain-symbols-file`: the only names that table lists.
    pub retain_symbols: Option<Vec<Vec<u8>>>,
    /// GNU `-N`: `.text` writable.
    pub writable_text: bool,
    /// Define GNU ld's PE script and emulation symbols (see `bald_pe_gnu_symbols`).
    pub gnu_symbols: bool,
    pub gnu_dll: bool,
    /// GNU ld's driver (`ld`, not ld.lld's MinGW driver or lld-link):
    /// BFD's relocation overflow checks and absolute SECREL and SECTION.
    pub gnu_ld: bool,
    pub leading_underscore: Option<bool>,
    /// The lld-link frontend omits the GNU `__image_base__` symbol.
    pub lld_link: bool,
    /// x86 `/noseh`.
    pub no_seh: bool,
    pub guard_longjmp: bool,
    pub guard_ehcont: bool,
    pub delay_load: Vec<String>,
    /// `/DELAY:UNLOAD`.
    pub delay_unload: bool,
    pub timestamp: u32,
    pub pdb_page_size: Option<u32>,
    pub pdb_source_path: Option<String>,
    /// The PDB's `* Linker *` environment: cwd, program, PDB path, command.
    pub pdb_environment: Option<[String; 4]>,
    pub natvis: Vec<(String, Vec<u8>)>,
    /// lld-link's `/PDBSTREAM`: (name, contents).
    pub pdb_streams: Vec<(String, Vec<u8>)>,
    /// lld-link's `/PRINT-SYMBOL-ORDER:file`.
    pub print_symbol_order: Option<std::path::PathBuf>,
    /// Undefined symbols to report (0: all); whether the note names `--error-limit`.
    pub error_limit: (usize, bool),
    /// Discard unreferenced COMDAT sections after duplicate selection.
    pub gc_sections: bool,
    /// Fold identical code and compatible COMDAT metadata.
    pub icf: IcfMode,
    /// lld-link's `/VERBOSE`: report the sections collection and folding remove.
    pub verbose: bool,
    /// GNU ld: no entry symbol starts at `.text`; warns (`true`) when `-e` named it.
    pub entry_fallback: Option<bool>,
    pub gnu_dll_only: bool,
    /// UTF-8 path stored in the CodeView RSDS record. `None` omits the PE
    /// debug directory entirely.
    pub pdb_path: Option<String>,
    /// Image output directory used to locate compiler type-server PDBs.
    pub type_server_dir: Option<std::path::PathBuf>,
    pub type_server_inputs: Vec<([u8; 16], std::path::PathBuf)>,
    /// The compiler PDB, as the merge finds it, whose place the PDB takes.
    pub replaced_type_server: Option<String>,
    pub ifcs: Option<std::sync::Arc<bald_pdb_type_server::ifc::Inputs>>,
    /// What the type merge needs of the objects, found while they were read.
    pub type_facts: bald_pdb_type_facts::ahead::Ready,
    /// Skip collecting `LinkOutput::exports` when no import library or definition file needs it.
    /// The PE image export directory is emitted regardless of this setting.
    pub skip_export_metadata: bool,
    /// GNU ld's `--base-file`: return the base relocations' RVAs.
    pub base_file: bool,
    pub export_all_symbols: bool,
    /// GNU ld's rule for a MinGW DLL: with nothing exported explicitly (no
    /// `dllexport`, `.def` or `--export`), export every global symbol.
    pub auto_export_all: bool,
    pub stdcall: bald_pe_write_types::StdcallExports,
    pub auto_export_eager_members: FxHashSet<String>,
    pub excluded_symbols: Vec<String>,
    /// `excluded_symbols` as a set when the list is long (see `AutoExportFilter::symbol_set`).
    pub excluded_symbol_set: Option<rustc_hash::FxHashSet<Vec<u8>>>,
    pub excluded_bytes: Vec<Vec<u8>>,
    pub excluded_raw_symbols: FxHashSet<Vec<u8>>,
    pub excluded_libraries: Vec<String>,
    pub excluded_modules: Vec<String>,
    /// GNU ld's `--version-script`, which hides automatic exports.
    pub version_script: Option<bald_version_script::VersionScript>,
    pub no_default_excludes: bool,
    /// Explicit `/EXPORT:` specifications supplied by the command line.
    pub exports: Vec<bald_pe_export_request::ExportRequest>,
    pub allow_multiple_definition: bool,
    /// Each object's name in the link map, and whether it is a thin archive's
    /// member; `Some` requests lld-link's `/LLDMAP` (`lld_map`), its
    /// link.exe-style `/MAP` (`msvc_map`), or both.
    pub map_names: Option<Vec<(String, bool)>>,
    pub lld_map: bool,
    pub msvc_map: bool,
    /// `/MAPINFO:EXPORTS`: `/MAP` lists the exports.
    pub map_exports: bool,
    /// Each object's PDB module and object file names, as lld-link's: the
    /// absolute object path, or an archive member and the absolute archive.
    pub pdb_names: Option<Vec<(String, String)>>,
    /// `/DEMANGLE:NO` leaves names in the map mangled.
    pub no_map_demangle: bool,
}

impl PeOptions {
    /// Whether the image names its PDB by a hash of what is in the PDB, as
    /// lld-link does: it is written into the image last. A hash of every
    /// input, known sooner, takes part in what is made before then (a
    /// checksum, a hash of the image) and is what patches can keep up.
    pub fn guid_of_pdb(&self) -> bool {
        self.pdb_path.is_some()
            && self.build_id.fixed_guid().is_none()
            && !(self.incremental_record || self.incremental || self.checksum || self.repro)
    }
    /// The compiler PDB whose identity the PDB may keep. It is known last:
    /// not where the image has a hash of what it says.
    pub fn replaced_server(&self) -> Option<&str> {
        let late = self.build_id.fixed_guid().is_none() && !(self.checksum || self.repro);
        self.replaced_type_server.as_deref().filter(|_| late)
    }
    /// An INSERT augments GNU ld's default layout instead of replacing it.
    pub fn gnu_default_layout(&self) -> bool {
        self.gnu_ld && self.script_sections.as_ref().is_none_or(|script| !script.inserts.is_empty())
    }

    /// Includes lld-link's `-lldmingw` mode, even when the driver is MSVC-style.
    pub fn mingw_symbols(&self) -> bool {
        !self.stdcall.msvc || self.stdcall.mingw
    }

    pub fn prefer_nonzero_weak(&self) -> bool {
        !self.gnu_ld && self.duplicate_weak.is_none()
    }

    /// GNU ld lets the driver override the target's C prefix.
    pub fn leading_underscore(&self) -> bool {
        let i386 = self.image.machine == bald_coff_types::IMAGE_FILE_MACHINE_I386;
        if self.gnu_ld { self.leading_underscore.unwrap_or(i386) } else { i386 }
    }

    /// The objects receiving growth slots when linking incrementally.
    pub fn slotted_inputs(&self) -> Option<&FxHashSet<String>> {
        self.incremental.then_some(self.incremental_inputs.as_ref()).flatten()
    }
}

/// What a link registers its ahead-of-time identity under.
pub fn identity_key(objects: &[CoffObject]) -> (usize, usize) {
    (objects.as_ptr() as usize, objects.len())
}

/// Deterministic identity shared by the PE CodeView record and PDB stream 1,
/// and the per-object digests it mixes, which an incremental snapshot records
/// too: as a link worked them out ahead (`bald_pe_guid::ahead`), if it did.
pub fn codeview_guid_and_digests(
    par: &bald_par::Par,
    objects: &[CoffObject],
    imports: &[ShortImport],
) -> ([u8; 16], Vec<[u8; 16]>) {
    // `collect` keeps input order, so the identity does not depend on
    // scheduling. The COFF timestamp is excluded for reproducible builds.
    let object_digests =
        bald_pe_guid::ahead::take(par, identity_key(objects), &|index| coff_content_digest(&objects[index]))
            .unwrap_or_else(|| par.iter(objects).map(coff_content_digest).collect());
    let mut hash = GuidHash::new();
    for (object, digest) in objects.iter().zip(&object_digests) {
        hash.object(&object.name, digest);
    }
    let mut import_hash = GuidImports::default();
    for import in imports {
        import_hash.record([
            import.machine.to_le_bytes().as_slice(),
            import.dll.as_slice(),
            import.name.as_slice(),
            import.import_name.as_slice(),
            import.import_type.to_le_bytes().as_slice(),
            import.identity_name_type().to_le_bytes().as_slice(),
            import.ordinal_or_hint.to_le_bytes().as_slice(),
        ]);
    }
    import_hash.mix_into(&mut hash);
    (hash.finish(), object_digests)
}

pub fn coff_content_digest(object: &CoffObject<'_>) -> [u8; 16] {
    coff_bytes_digest(object.data).expect("a parsed COFF object has a complete file header")
}

/// `coff_content_digest` of an object's bytes, without parsing them: none
/// if they are too short to hold a file header.
pub fn coff_bytes_digest(data: &[u8]) -> Option<[u8; 16]> {
    if bald_coff_archive::is_bigobj(data) {
        let header_identity = Le::read::<u64>(data, 0)?;
        return Some(twox_hash::XxHash3_128::oneshot_with_seed(header_identity, data.get(12..)?).to_le_bytes());
    }
    // TimeDateStamp (bytes 4..8) is excluded for a reproducible debug ID.
    if data.len() < 20 {
        return None;
    }
    let header_identity = u32::from_le_bytes(data[..4].try_into().ok()?) as u64;
    Some(twox_hash::XxHash3_128::oneshot_with_seed(header_identity, &data[8..]).to_le_bytes())
}

#[cfg(test)]
mod guid_hash_tests {
    use bald_binary_read::endian::{ByteOrder, Le};
    use bald_coff::CoffObject;
    use bald_coff_types::{IMAGE_FILE_MACHINE_AMD64, IMAGE_FILE_MACHINE_ARM64};

    use super::coff_content_digest;
    use bald_pe_guid::GuidHash;

    fn digest(parts: &[&[u8]]) -> [u8; 16] {
        let mut hash = GuidHash::new();
        for part in parts {
            hash.mix(part);
        }
        hash.finish()
    }

    #[test]
    fn debug_identity_distinguishes_content_and_field_boundaries() {
        assert_ne!(digest(&[b"abc"]), digest(&[b"abd"]));
        assert_ne!(digest(&[b"ab", b"c"]), digest(&[b"a", b"bc"]));
    }

    #[test]
    fn bigobj_identity_ignores_its_timestamp_without_ignoring_header_fields() {
        let mut bytes = vec![0; 56];
        bytes[..8].copy_from_slice(&[0, 0, 255, 255, 2, 0, 0x64, 0x86]);
        bytes[12..28].copy_from_slice(&[
            0xc7, 0xa1, 0xba, 0xd1, 0xee, 0xba, 0xa9, 0x4b, 0xaf, 0x20, 0xfa, 0xf6, 0x6a, 0xa4, 0xdc, 0xb8,
        ]);
        let initial = coff_content_digest(&CoffObject::parse("big", &bytes).unwrap());
        Le::put_at(&mut bytes, 8, 123u32);
        assert_eq!(initial, coff_content_digest(&CoffObject::parse("big", &bytes).unwrap()));
        Le::put_at::<u16>(&mut bytes, 6, IMAGE_FILE_MACHINE_ARM64);
        assert_ne!(initial, coff_content_digest(&CoffObject::parse("big", &bytes).unwrap()));
    }

    #[test]
    fn coff_identity_ignores_only_the_timestamp() {
        fn object(timestamp: u32, characteristics: u16) -> Vec<u8> {
            let mut bytes = vec![0; 20];
            Le::put_at::<u16>(&mut bytes, 0, IMAGE_FILE_MACHINE_AMD64);
            Le::put_at::<u32>(&mut bytes, 4, timestamp);
            Le::put_at::<u16>(&mut bytes, 18, characteristics);
            bytes
        }

        let first_bytes = object(1, 0);
        let timestamp_bytes = object(2, 0);
        let content_bytes = object(1, 1);
        let first = CoffObject::parse("first.obj", &first_bytes).unwrap();
        let timestamp = CoffObject::parse("timestamp.obj", &timestamp_bytes).unwrap();
        let content = CoffObject::parse("content.obj", &content_bytes).unwrap();

        assert_eq!(coff_content_digest(&first), coff_content_digest(&timestamp));
        assert_ne!(coff_content_digest(&first), coff_content_digest(&content));
    }
}

/// Symbols named by `/INCLUDE:` and LLD `/ENTRY:` directives. They are link roots even without
/// relocations and must remain diagnosed if no object or import defines them.
pub fn collect_forced_symbols<'a>(objects: &'a [CoffObject<'a>], gnu: bool) -> Result<Vec<&'a [u8]>> {
    let mut out = Vec::new();
    let mut seen: FxHashSet<&[u8]> = FxHashSet::default();
    let mut i386_entries: FxHashSet<&[u8]> = FxHashSet::default();
    for object in objects {
        for name in object.directive_values(bald_coff_directive_option::DirectiveOption::Include) {
            if name.is_empty() {
                bail!("{}: /INCLUDE directive has an empty symbol", object.name);
            }
            if seen.insert(name) {
                out.push(name);
            }
        }
        if !gnu {
            for name in object.directive_values(bald_coff_directive_option::DirectiveOption::Entry) {
                if name.is_empty() {
                    bail!("{}: /ENTRY directive has an empty symbol", object.name);
                }
                let name =
                    if object.header.machine == bald_coff_types::IMAGE_FILE_MACHINE_I386 && !name.starts_with(b"?") {
                        if !i386_entries.insert(name) {
                            continue;
                        }
                        objects
                            .iter()
                            .flat_map(|object| object.symbols.iter().map(move |symbol| object.symbol_name(symbol)))
                            .find(|symbol| symbol.strip_prefix(b"_") == Some(name))
                            .unwrap_or(name)
                    } else {
                        name
                    };
                if seen.insert(name) {
                    out.push(name);
                }
            }
        }
    }
    Ok(out)
}

pub struct ImportSelection<'a> {
    pub alternate_names: &'a FxHashMap<&'a [u8], &'a [u8]>,
    pub defined: &'a names::NameMap<'a, ()>,
    pub coff_weak: &'a FxHashMap<&'a [u8], &'a [u8]>,
    /// By the import's name.
    pub available: &'a FxHashMap<&'a [u8], &'a ShortImport>,
    /// What long chains of the two maps' aliases lead to: an import, and
    /// whether to its slot.
    pub ends: bald_pe_names::chains::Ends<Option<(&'a ShortImport, bool)>>,
    pub needed: &'a mut Vec<import::Needed>,
    pub needed_seen: &'a mut FxHashSet<BString>,
    pub thunk_symbols: &'a mut Vec<BString>,
    pub thunk_seen: &'a mut FxHashSet<BString>,
}

pub fn select_import(name: &[u8], selection: &mut ImportSelection<'_>) -> bool {
    let step = |current| {
        // A real definition or a COFF auxiliary weak alias wins over a
        // `/ALTERNATENAME` directive at every point in an alias chain.
        if selection.defined.contains_key(current) {
            return Err(None);
        }
        if let Some(&next) = selection.coff_weak.get(current) {
            return Ok(next);
        }
        let slot = current.strip_prefix(b"__imp_").and_then(|base| selection.available.get(base));
        if let Some(&import) = slot.or_else(|| selection.available.get(current)) {
            return Err(Some((import, slot.is_some())));
        }
        selection.alternate_names.get(current).copied().ok_or(None)
    };
    let aliases = || selection.coff_weak.keys().chain(selection.alternate_names.keys()).copied();
    // A cycle has no defined destination and remains unresolved.
    let Some((import, slot)) = selection.ends.follow(name, None, step, aliases) else {
        return false;
    };
    let base = import.name.as_slice();
    if !selection.needed_seen.contains(base) {
        selection.needed_seen.insert(BString::from(base));
        selection.needed.push(import::Needed {
            dll: import.dll.clone(),
            symbol: BString::from(base),
            name: import.import_name.clone(),
            hint: import.ordinal_or_hint,
            by_ordinal: import.ordinal().is_some(),
        });
    }
    // A bare code reference (no __imp_ prefix) needs a thunk. A forced
    // data import has no relocation to resolve, but still keeps its
    // IAT entry and import descriptor live.
    if !slot && import.import_type == IMPORT_TYPE_CODE && !selection.thunk_seen.contains(base) {
        selection.thunk_seen.insert(BString::from(base));
        selection.thunk_symbols.push(BString::from(base));
    }
    true
}

/// Canonical output-section name: everything before a COFF grouping `$`
/// (`.text$mn` → `.text`), so grouped contributions coalesce.
pub fn canonical(name: &[u8]) -> &[u8] {
    bald_coff_types::subsection::Namespace::of(name).bytes()
}

/// An output section accumulating input contributions.
#[derive(Clone)]
pub struct OutSec {
    /// One-based PE header number assigned by layout. Hidden sections have
    /// none and a merged range inherits its parent’s number.
    pub number: Option<std::num::NonZeroU16>,
    pub name: Vec<u8>,
    pub chars: u32,
    pub align: u64,
    pub size: u64,     // virtual size (bytes actually used)
    pub rva: u64,      // assigned by layout
    pub file_off: u64, // assigned by layout (0 for .bss)
    pub has_raw: bool, // any initialized data?
    /// None means the entire section; merges retain the last initialized byte.
    pub initialized_size: Option<u64>,
}
impl OutSec {
    /// Joins a section of characteristics `source` to this one, whose
    /// `has_raw` already covers both: code makes it code.
    pub fn take_contents_of(&mut self, source: u32) {
        use bald_coff_types::{IMAGE_SCN_CNT_CODE, IMAGE_SCN_CNT_INITIALIZED_DATA, IMAGE_SCN_CNT_UNINITIALIZED_DATA};
        if source & IMAGE_SCN_CNT_CODE != 0 {
            self.chars = (self.chars | IMAGE_SCN_CNT_CODE)
                & !(IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_CNT_UNINITIALIZED_DATA);
        } else if self.has_raw && self.chars & IMAGE_SCN_CNT_CODE == 0 {
            self.chars = (self.chars | IMAGE_SCN_CNT_INITIALIZED_DATA) & !IMAGE_SCN_CNT_UNINITIALIZED_DATA;
        }
    }

    /// PE and snapshot records encode a hidden section as zero.
    #[inline]
    pub fn number(&self) -> u16 {
        self.number.map_or(0, std::num::NonZeroU16::get)
    }

    /// Layout assigns the RVA and file offset. Until a merge limits the initialized
    /// extent, a file-backed section stores its entire virtual size.
    #[inline]
    pub fn unplaced(name: &[u8], chars: u32, align: u64, size: u64, has_raw: bool) -> Self {
        Self {
            number: None,
            name: name.to_vec(),
            chars,
            align,
            size,
            rva: 0,
            file_off: 0,
            has_raw,
            initialized_size: None,
        }
    }

    pub fn raw_size(&self) -> u64 {
        if self.has_raw { self.initialized_size.unwrap_or(self.size) } else { 0 }
    }
}

pub struct DebugPlan {
    pub directory_size: u32,
    pub cet_off: Option<u64>,
    pub timestamp: u32,
    pub out: OutputSectionId,
    pub directory_off: u64,
    pub record_off: u64,
    pub record_size: u32,
    pub guid: [u8; 16],
    /// Each object's `coff_content_digest`, in input order.
    pub object_digests: Vec<[u8; 16]>,
    /// The CodeView path validated while the debug section was planned.
    pub pdb_path: String,
    /// The extended DLL characteristics record's value, at `cet_off`.
    pub ex_characteristics: u32,
    /// A `/BUILD-ID` CodeView record with no PDB behind it.
    pub build_id_only: bool,
    /// The record is zeros (`/DEBUG:DWARF`), with no signature or GUID.
    pub unsigned_record: bool,
}

impl DebugPlan {
    /// Whether the CodeView record names a PDB this link writes.
    pub fn has_pdb(&self) -> bool {
        self.record_size != 0 && !self.build_id_only
    }
}

/// Import metadata contributed by a traditional GNU/MinGW import library.
/// Those archives contain ordinary COFF `.idata$2`/`$4`/`$5`/`$6`/`$7`
/// sections instead of Microsoft's compact short-import records.
#[derive(Clone, Copy)]
pub struct TraditionalImportPlan {
    pub out: OutputSectionId,
    pub dir_off: u64,
    pub dir_size: u64,
    pub iat_off: u64,
    pub iat_size: u64,
}

pub struct LinkOutput<'a> {
    pub recording: Recording<PendingRecord<'a>>,
    pub image: bald_pe_image_buf::ImageBuf,
    pub pdb: Option<Vec<u8>>,
    pub exports: Vec<ExportSymbol>,
    /// The `/LLDMAP` text, when `PeOptions::lld_map` asked for it.
    pub map: Option<Vec<u8>>,
    /// The `/MAP` text, when `PeOptions::msvc_map` asked for it.
    pub msvc_map: Option<Vec<u8>>,
    /// The base relocations' RVAs, in order, when `PeOptions::base_file`.
    pub base_relocations: Option<Vec<u64>>,
    /// Diagnostics the link survived (`/FORCE`), for the driver to report.
    pub warnings: Vec<bald_pe_warning::Warning>,
}

/// Records an /INCREMENTAL link leaves for after the build is released.
pub type PendingRecord<'a> = Box<dyn FnOnce(&bald_par::Par, &PeOptions, &[ShortImport], &[u8]) -> Recorded + Send + 'a>;
pub enum Recording<P> {
    Deferred(P),
    Ready(Recorded),
}
#[derive(Default)]
pub struct Recorded {
    pub incremental: Option<Vec<u8>>,
    pub state: Option<RecordedState>,
}
pub struct RecordedState {
    pub bytes: Vec<u8>,
    pub uses: Option<bald_pdb_uses::uses::UseTables<Vec<u8>>>,
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
#[repr(u8)]
pub enum Disposition {
    #[default]
    Retained,
    Discarded,
    /// Selected before GC, so definitions still conflict under /OPT:REF.
    Collected,
}
/// Where an input section landed: (out-section index, offset within it).
#[derive(Clone, Copy, Default)]
pub struct Placement {
    /// Statement sequence, retained when zero-sized inputs share offsets.
    /// `u32::MAX` in a section that `discard_by_script` dropped.
    pub script_sequence: u32,
    pub out: OutputSectionId,
    pub off: u64,
    pub disposition: Disposition,
    /// Symbols stay live, but the representative owns the bytes and relocations.
    pub folded: bool,
    /// A displaced earlier COMDAT retains local addresses, not external definitions.
    pub local_only: bool,
}

impl Placement {
    /// Dropped by COMDAT selection or as a droppable section, rather than
    /// collected by /OPT:REF: it has no address, and its definitions lost.
    pub fn discarded(&self) -> bool {
        self.disposition == Disposition::Discarded
    }
    pub fn dropped(&self) -> bool {
        self.disposition != Disposition::Retained
    }
    /// Drop a section that a linker script's /DISCARD/ names, unless
    /// something else has dropped it already.
    pub fn discard_by_script(&mut self) {
        if !self.dropped() {
            self.disposition = Disposition::Discarded;
            self.script_sequence = u32::MAX;
        }
    }
    pub fn discarded_by_script(&self) -> bool {
        self.discarded() && self.script_sequence == u32::MAX
    }
    pub fn collected(&self) -> bool {
        self.disposition == Disposition::Collected
    }
}

#[derive(Clone, Copy)]
pub struct Def {
    pub rva: u64,
    // A defined symbol's containing output section, for SECREL.
    pub out: OutputSectionId,
    source: Option<InputSource>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct InputSource(std::num::NonZeroU64);

impl InputSource {
    fn checked(object: usize, symbol: usize) -> Option<Self> {
        if object >= u32::MAX as usize || symbol >= u32::MAX as usize {
            return None;
        }
        std::num::NonZeroU64::new(!(((object as u64) << 32) | symbol as u64)).map(Self)
    }

    fn packed(self) -> u64 {
        !self.0.get()
    }
}

impl Def {
    pub fn from_input(rva: u64, out: OutputSectionId, object: usize, symbol: usize) -> Self {
        let source = InputSource::checked(object, symbol).expect("COFF input indices fit below u32::MAX");
        Self { rva, out, source: Some(source) }
    }

    pub fn synthetic(rva: u64, out: OutputSectionId) -> Self {
        Self { rva, out, source: None }
    }

    pub fn is_source(self, object: usize, symbol: usize) -> bool {
        self.source.is_some() && self.source == InputSource::checked(object, symbol)
    }

    /// The defining input's (object, symbol-table index).
    pub fn source(self) -> Option<(usize, usize)> {
        self.source.map(|s| ((s.packed() >> 32) as usize, s.packed() as u32 as usize))
    }

    pub fn source_object(self) -> Option<usize> {
        self.source.map(|s| (s.packed() >> 32) as usize)
    }
}

pub type RelocTarget = bald_pe_write_types::RelocTarget;
/// Find a loader-visible section for a synthetic address. Hidden merged
/// ranges share the parent's section number; the earliest RVA is the parent.
///
/// ```compile_fail,E0061
/// use bald_pe_write_plan::{OutSec, section_at_rva};
/// fn crossed(sections: &[OutSec; 2], foreign_numbers: &[u16; 2]) {
///     section_at_rva(sections, foreign_numbers, 10);
/// }
/// ```
pub fn section_at_rva(sections: &[OutSec], rva: u64) -> Option<OutputSectionId> {
    sections
        .iter()
        .enumerate()
        .filter(|(_, section)| section.number.is_some() && section.rva <= rva && rva - section.rva < section.size)
        .min_by_key(|(_, section)| section.rva)
        .map(|(index, _)| OutputSectionId::from_usize_unchecked(index))
}

/// PE uses the same deterministic growth ladder as ELF incremental links.
pub fn incremental_slot(object: &CoffObject<'_>, index: usize) -> u64 {
    let section = &object.sections[index];
    if slot_eligible(object.section_name_at(index)) && section.characteristics & IMAGE_SCN_CNT_UNINITIALIZED_DATA == 0 {
        bald_incremental_slots::pe_slot_of(u64::from(section.size_of_raw_data))
    } else {
        u64::from(section.contribution_size())
    }
}

/// What `/INCREMENTAL` reserves for a section of an object without slots (`cold_slot_of`).
pub fn cold_slot(object: &CoffObject<'_>, index: usize) -> u64 {
    let section = &object.sections[index];
    if section.characteristics & IMAGE_SCN_CNT_UNINITIALIZED_DATA != 0 {
        return u64::from(section.size_of_raw_data.max(section.virtual_size));
    }
    let (size, name) = (u64::from(section.size_of_raw_data), object.section_name_at(index));
    bald_incremental_slots::cold_slot_of(size, slot_eligible(name), name.starts_with(b".rsrc"))
}

fn slot_eligible(name: &[u8]) -> bool {
    [b".text".as_slice(), b".data", b".rdata", b".xdata"]
        .iter()
        .any(|prefix| name == *prefix || name.strip_prefix(*prefix).is_some_and(|tail| tail.starts_with(b"$")))
}

pub fn output_range(file_len: usize, offset: u64, width: usize, field: &str) -> Result<std::ops::Range<usize>> {
    let start = usize::try_from(offset).map_err(|conversion_error| {
        int_context_message(conversion_error, format!("PE {field} offset exceeds usize"))
    })?;
    let end = start.checked_add(width).with_context(|| format!("PE {field} range overflows usize"))?;
    if end > file_len {
        anyhow::bail!("PE {field} range {start:#x}..{end:#x} exceeds the {file_len:#x}-byte image");
    }
    Ok(start..end)
}

pub fn aligned_size(value: u64, alignment: u64) -> Result<u64> {
    bald_arithmetic::checked_align_up(value, alignment).context("PE section size overflows while aligning")
}

/// Caller-owned destination for an immutable, completed PE image.
pub type ImageWriter<'a> = dyn Fn(&bald_par::Par, ImagePart<'_>) -> anyhow::Result<()> + Sync + 'a;
/// What an `ImageWriter` is to write.
pub enum ImagePart<'a> {
    Whole(&'a [u8]),
    /// Bytes at an offset of the image written before.
    At(u64, &'a [u8]),
}
/// Where the image is built: given its length and room to grow, the output file's mapping.
pub type ImageTarget<'a> = dyn Fn(&bald_par::Par, usize, usize) -> Option<bald_pe_image_buf::ImageBuf> + Sync + 'a;

#[test]
fn import_roles_share_a_specification_but_not_a_loader_slot() {
    assert_eq!(size_of::<ImportEntry>(), 4);
    let imports = Importable { names: vec![(1, 0), (2, 1), (3, u32::MAX - 1), (4, u32::MAX)], ..Importable::default() };
    for i in [0, 2] {
        let slot = imports.entry(i);
        let thunk = imports.entry(i + 1);
        assert_eq!(slot.cell_spec(), Some(thunk.spec()));
        assert!(thunk.is_thunk());
        assert_eq!(thunk.cell_spec(), None);
    }
    assert_eq!(imports.entries().last().unwrap().1.spec(), u32::MAX >> 1);
}
