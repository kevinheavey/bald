mod security;
mod warnings;
use anyhow::{Context, Result};
use bald_aarch64_encoding::GNU_PROPERTY_AARCH64_FEATURE_1_AND;
use bald_dso_definitions::{Definitions, DsoSym, KeyListBuilder, Map};
use bald_dso_tables::{
    NeededVersion, Tables, Versions, cast_slice, dynsym, headers, linked_strtab, parse_verdef, parse_verneed,
    parse_versym,
};
use bald_elf_abi::{Dyn, Ehdr, Shdr, Sym};
use bald_elf_string_table::{c_str, validate_elf_string_table};
use bald_elf_types::{
    DT_NEEDED, DT_RPATH, DT_RUNPATH, DT_SONAME, EM_AARCH64, SHT_DYNAMIC, SHT_DYNSYM, SHT_NOBITS, SHT_NOTE, STB_LOCAL,
    STB_WEAK, STT_FUNC, STT_GNU_IFUNC, STT_NOTYPE, STT_TLS, VER_NDX_GLOBAL, VERSYM_HIDDEN, parse_gnu_properties,
};
use bald_error::implementation::{message as msg, missing_message};
use bald_input_storage::LinkStorage;
use bald_par::{Par, ParIteratorExt};
use rayon::iter::{IndexedParallelIterator, ParallelIterator};
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum DsoRefKind {
    Strong,
    Weak,
    Needed,
}
#[derive(Clone, Copy)]
pub struct DsoRef<'link> {
    pub variant_cc: bool,
    /// Requested identity: `base@version` for versioned symbol references.
    pub name: &'link [u8],
    pub kind: DsoRefKind,
    /// ELF type from an undefined dynsym entry. DT_NEEDED records share this
    /// compact representation and use STT_NOTYPE.
    pub sym_type: u8,
    /// The reference asks for a version (`foo@GLIBC_2.2.5`), which only a
    /// library's versioned definition can answer. Fits in the padding.
    pub versioned: bool,
    pub symbol_index: u32,
}
const _: [(); 24] = [(); std::mem::size_of::<DsoRef<'static>>()];
#[derive(Clone)]
pub struct SharedObject<'link> {
    dynsym_base: usize,
    /// Input scan rank; equal ranks belong to one archive group. Zero when unknown.
    pub rank: u32,
    /// Reconsider as-needed definitions when this archive group is rescanned.
    pub grouped: bool,
    pub has_variant_cc: bool,
    pub has_tls_definitions: bool,
    pub has_ifunc_definitions: bool,
    /// No definition can carry a version without a parsed version-definition table.
    pub has_version_definitions: bool,
    pub name: String,
    pub soname: Vec<u8>,
    pub defs: Definitions<'link>,
    /// Strong undefined dynsym names, with any requested version and provider.
    pub strong_undefs: Vec<(&'link [u8], Option<NeededVersion<'link>>)>,
    /// Undefined names resolved by the GNU DT_NEEDED closure during extraction.
    pub extraction_resolved: rustc_hash::FxHashSet<&'link [u8]>,
    /// DT_NEEDED entries; runpath below uses DT_RUNPATH, else DT_RPATH.
    pub needed: Vec<&'link [u8]>,
    pub audit: Vec<&'link [u8]>,
    pub runpath: Vec<&'link [u8]>,
    /// Dynamic references: strong/weak undefined symbols and DT_NEEDED
    /// library names, including symbol types for positional DSO resolution.
    pub refs: Vec<DsoRef<'link>>,
    /// Loaded under --as-needed: only record DT_NEEDED if actually used.
    pub as_needed: bool,
    /// GNU LTO already settled COMMON demand at the original input positions.
    pub common_checked: bool,
    /// Loaded through DT_NEEDED: bind weak regular references without a direct dependency.
    pub indirect: bool,
    /// Archive member, with its -static mode; None for an ordinary DSO input.
    pub archive_mode: Option<bool>,
    /// Dependencies join the link under `--copy-dt-needed-entries`.
    pub copy_needed: bool,
    /// Loaded as an explicit --copy-dt-needed-entries dependency.
    pub copied_dependency: bool,
    /// DF_1_PIE distinguishes an executable from a shared-library input.
    pub is_pie: bool,
    pub e_machine: u16,
    /// Widened from ELFCLASS32: tells a riscv32 DSO from a riscv64 one.
    pub elf32: bool,
    /// Transcoded from big-endian: which byte order of its machine it is.
    pub big_endian: bool,
    /// The section headers, which say how aligned a copied definition is.
    sections: &'link warnings::Sections<'link>,
    /// Processor-specific ELF flags used when a DSO selects the target and to
    /// enforce RISC-V ABI compatibility across every input kind.
    pub e_flags: u32,
    /// GNU_PROPERTY_AARCH64_FEATURE_1_AND for `-z gcs-report-dynamic`, else zero.
    pub aarch64_features: u32,
}
impl<'link> SharedObject<'link> {
    /// A copy with `defs` in place of this library's definitions, sparing
    /// the clone of a large table that is about to be filtered.
    pub fn with_defs(&self, defs: Map<'link>) -> Self {
        Self {
            dynsym_base: self.dynsym_base,
            rank: self.rank,
            grouped: self.grouped,
            has_variant_cc: self.has_variant_cc,
            has_tls_definitions: self.has_tls_definitions,
            has_ifunc_definitions: self.has_ifunc_definitions,
            has_version_definitions: self.has_version_definitions,
            name: self.name.clone(),
            soname: self.soname.clone(),
            defs: Definitions::eager(defs),
            strong_undefs: self.strong_undefs.clone(),
            extraction_resolved: self.extraction_resolved.clone(),
            needed: self.needed.clone(),
            audit: self.audit.clone(),
            runpath: self.runpath.clone(),
            refs: self.refs.clone(),
            as_needed: self.as_needed,
            common_checked: self.common_checked,
            indirect: self.indirect,
            archive_mode: self.archive_mode,
            copy_needed: self.copy_needed,
            copied_dependency: self.copied_dependency,
            is_pie: self.is_pie,
            e_machine: self.e_machine,
            elf32: self.elf32,
            big_endian: self.big_endian,
            sections: self.sections,
            e_flags: self.e_flags,
            aarch64_features: self.aarch64_features,
        }
    }
}
/// DSO definition/reference nominations in library order; GNU's final policy
/// filters incompatible late definitions before exporting regular symbols.
pub fn export_candidate_names<'link>(dsos: &[SharedObject<'link>], needed: &[SharedObject<'link>]) -> Vec<&'link [u8]> {
    let capacity = (dsos.iter().chain(needed)).map(|dso| dso.defs.len() + dso.refs.len()).sum();
    let mut names = Vec::with_capacity(capacity);
    for dso in dsos.iter().chain(needed) {
        match dso.defs.key_slice() {
            Some(keys) => names.extend_from_slice(keys),
            None => names.extend(dso.defs.keys().copied()),
        }
        let refs = dso.refs.iter().filter(|reference| reference.kind != DsoRefKind::Needed);
        names.extend(refs.map(|reference| reference.name));
    }
    names
}
/// Map [`export_candidate_names`] in the order of its nominations.
/// Large libraries already have a contiguous key list, so borrow that list
/// and give each library a disjoint range of the result.
pub fn map_export_names<'link, T: Send + Copy>(
    par: &Par,
    (dsos, needed): (&[SharedObject<'link>], &[SharedObject<'link>]),
    lookup: impl Fn(&'link [u8]) -> Option<T> + Sync,
) -> Vec<Option<T>> {
    const LARGE: usize = 4096;
    let libraries = dsos.iter().chain(needed);
    // Keep the flat parallel walk for small inputs and for long lists
    // that the range walk below would have to process serially.
    if !libraries.clone().any(|dso| dso.defs.key_count() >= LARGE)
        || libraries.clone().any(|dso| dso.defs.key_slice().is_none() && dso.defs.len() >= LARGE)
    {
        return par.iter(&export_candidate_names(dsos, needed)).map(|&name| lookup(name)).collect();
    }
    let refs = |r: &&DsoRef<'link>| r.kind != DsoRefKind::Needed;
    let count = |dso: &SharedObject<'link>| dso.defs.len() + dso.refs.iter().filter(refs).count();
    let mut result = vec![None; libraries.clone().map(count).sum()];
    let mut rest = result.as_mut_slice();
    let ranges: Vec<_> = libraries.map(|dso| (dso, rest.split_off_mut(..count(dso)).unwrap())).collect();
    par.into_iter(ranges).for_each_par(|par, (dso, part)| {
        let (definitions, references) = part.split_at_mut(dso.defs.len());
        if let Some(keys) = dso.defs.key_slice() {
            par.iter_mut(definitions).zip(keys).with_min_len(256).for_each(|(id, &name)| *id = lookup(name));
        } else {
            for (id, name) in definitions.iter_mut().zip(dso.defs.keys()) {
                *id = lookup(name);
            }
        }
        let mut rest = references;
        for names in dso.refs.split(|r| r.kind == DsoRefKind::Needed).filter(|x| !x.is_empty()) {
            let slots = rest.split_off_mut(..names.len()).unwrap();
            par.iter_mut(slots).zip(names).with_min_len(256).for_each(|(id, r)| *id = lookup(r.name));
        }
    });
    result
}
/// The [`export_candidate_names`] that `keep` accepts, in the same order.
pub fn export_candidates_where<'link>(
    par: &Par,
    libraries: (&[SharedObject<'link>], &[SharedObject<'link>]),
    keep: impl Fn(&[u8]) -> bool + Sync,
) -> Vec<&'link [u8]> {
    filter_exports::<false>(par, libraries, keep)
}

/// [`export_candidates_where`] for bounds. `keep` must reject names containing `@`.
pub fn export_bounds_where<'link>(
    par: &Par,
    libraries: (&[SharedObject<'link>], &[SharedObject<'link>]),
    keep: impl Fn(&[u8]) -> bool + Sync,
) -> Vec<&'link [u8]> {
    filter_exports::<true>(par, libraries, keep)
}

fn filter_exports<'link, const BOUNDS: bool>(
    par: &Par,
    (dsos, needed): (&[SharedObject<'link>], &[SharedObject<'link>]),
    keep: impl Fn(&[u8]) -> bool + Sync,
) -> Vec<&'link [u8]> {
    par.iter(dsos)
        .chain(par.iter(needed))
        .flat_map_iter_par(|par, dso| {
            let keys = if BOUNDS { dso.defs.base_key_slice() } else { dso.defs.key_slice() };
            let mut names: Vec<_> = match keys {
                Some(keys) if keys.len() >= 8192 => {
                    par.iter(keys).with_min_len(1024).copied().filter(|name| keep(name)).collect()
                }
                Some(keys) => keys.iter().copied().filter(|name| keep(name)).collect(),
                None => dso.defs.keys().copied().filter(|name| keep(name)).collect(),
            };
            let refs = dso.refs.iter().filter(|r| r.kind != DsoRefKind::Needed);
            names.extend(refs.map(|r| r.name).filter(|name| keep(name)));
            names
        })
        .collect()
}
/// [`export_candidate_names`], each definition with its cached `name_confirm` under `keys`.
pub fn export_candidates<'link>(
    par: &Par,
    (dsos, needed): (&[SharedObject<'link>], &[SharedObject<'link>]),
    keys: &bald_input_name::NameHashKeys,
) -> Vec<(&'link [u8], Option<u64>)> {
    par.iter(dsos)
        .chain(par.iter(needed))
        .map_par(|par, dso| (dso, dso.defs.confirms(par, keys)))
        .flat_map_iter(|(dso, confirms)| {
            let refs = dso.refs.iter().filter(|reference| reference.kind != DsoRefKind::Needed);
            (dso.defs.keys().enumerate().map(move |(at, &name)| (name, confirms.map(|hashes| hashes[at]))))
                .chain(refs.map(|reference| (reference.name, None)))
        })
        .collect()
}
/// The first of `dsos` that defines `name`, as [`SharedObject::definition`]
/// has it, with the key it came with and the symbol.
pub fn first_definition<'a, 'link: 'a, K>(
    dsos: impl IntoIterator<Item = (K, &'a SharedObject<'link>)>,
    name: &[u8],
) -> Option<(K, &'link DsoSym<'link>)> {
    let hash = bald_elf_hash::gnu_hash(name);
    let versioned = memchr::memchr(b'@', name).is_some();
    dsos.into_iter().find_map(|(key, dso)| {
        let symbol = dso.defs.get_with(name, || hash);
        let symbol = symbol.or_else(|| versioned.then(|| dso.default_version(name)).flatten())?;
        Some((key, *symbol))
    })
}
impl<'link> SharedObject<'link> {
    /// The names that [`SharedObject::definition`] finds, apart from `name@@V`.
    #[inline]
    pub fn keys(&self) -> impl Iterator<Item = &&'link [u8]> + '_ {
        self.defs.keys()
    }

    #[inline]
    pub fn key_count(&self) -> usize {
        self.defs.len()
    }

    /// The names of the references that say what type they expect.
    #[inline]
    pub fn typed_names(&self) -> impl Iterator<Item = &'link [u8]> + '_ {
        let typed = |r: &&DsoRef<'_>| r.kind != DsoRefKind::Needed && r.sym_type != STT_NOTYPE;
        self.refs.iter().filter(typed).map(|r| r.name)
    }

    #[inline]
    pub fn reference_count(&self) -> usize {
        self.refs.len()
    }

    /// Resolve @@ requests through the default definition, without extra DSO keys.
    #[inline]
    pub fn definition(&self, name: &[u8]) -> Option<&&'link DsoSym<'link>> {
        self.defs.get(name).or_else(|| self.default_version(name))
    }
    #[cold]
    fn default_version(&self, name: &[u8]) -> Option<&&'link DsoSym<'link>> {
        let at = memchr::memchr_iter(b'@', name).find(|&at| name.get(at + 1) == Some(&b'@'))?;
        let symbol = self.defs.get(&name[..at])?;
        (symbol.version == Some(&name[at + 2..])).then_some(symbol)
    }
    /// The index `.gnu.hash` resolves `name` to, as `defs` would; None without a covering table.
    pub fn hashed_definition(&self, name: &[u8]) -> Option<Option<u32>> {
        self.defs.hashed(name).map(|index| index.map(|index| index as u32))
    }
    pub fn definition_index(&self, symbol: &DsoSym<'_>) -> u32 {
        (((std::ptr::from_ref(symbol) as usize).saturating_sub(self.dynsym_base)) / std::mem::size_of::<DsoSym<'_>>())
            as u32
    }
    /// Original input ABI, retained outside the hot DSO record.
    pub fn osabi(&self) -> u8 {
        self.sections.osabi
    }
    pub fn has_common_definitions(&self) -> bool {
        self.sections.has_common
    }
    pub fn has_section_headers(&self) -> bool {
        !self.sections.headers.is_empty()
    }
    pub fn link_warnings(&self) -> &[(&'link [u8], &'link [u8])] {
        self.sections.warnings
    }
    /// A ppc32 library's `.gnu.attributes` (GNU personality), else empty.
    pub fn gnu_attributes(&self) -> &'link [u8] {
        self.sections.gnu_attributes
    }
    /// Source provenance survives moves and clones without growing this hot struct.
    pub fn source_identity(&self) -> usize {
        self.sections.headers.as_ptr() as usize
    }
    /// LLD copy alignment: trailing address zeros capped by section alignment.
    pub fn copy_alignment(&self, symbol: &DsoSym<'_>) -> u64 {
        let address = if symbol.value == 0 { u32::MAX } else { symbol.value.trailing_zeros() };
        let index = usize::from(symbol.location().0);
        let section = self.sections.headers.get(index).filter(|_| index != 0);
        let log2 = address.min(section.map_or(u32::MAX, |section| section.sh_addralign.max(1).trailing_zeros()));
        if log2 > 31 { 1 } else { 1 << log2 }
    }
    /// Initialized strong non-TLS data displaces COMMON, including typed
    /// zero-sized labels. Nonempty NOBITS data only enlarges its storage.
    pub fn displaces_common(&self, symbol: &DsoSym<'_>) -> bool {
        self.enlarges_common(symbol)
            && !symbol.is_common()
            && (self.sections.headers.get(usize::from(symbol.location().0)))
                .is_none_or(|section| symbol.size == 0 || section.sh_type != SHT_NOBITS)
    }
    /// Only non-TLS strong data definitions enlarge regular COMMON storage.
    pub fn enlarges_common(&self, symbol: &DsoSym<'_>) -> bool {
        !symbol.weak && !matches!(symbol.sym_type, STT_FUNC | STT_GNU_IFUNC | STT_TLS)
    }
}
impl<'link> SharedObject<'link> {
    pub fn parse(
        par: &Par,
        storage: &'link LinkStorage,
        name: String,
        fallback_soname: &str,
        data: &'link [u8],
        as_needed: bool,
    ) -> Result<Self> {
        Self::parse_with_policy(par, storage, name, fallback_soname.as_bytes(), data, as_needed, false)
    }
    /// A native path's fallback DT_NEEDED identity is an ELF byte string.
    /// Defined version index zero is GNU's unversioned spelling; LLD rejects it.
    pub fn parse_with_policy(
        par: &Par,
        storage: &'link LinkStorage,
        name: String,
        fallback_soname: &[u8],
        data: &'link [u8],
        as_needed: bool,
        lld: bool,
    ) -> Result<Self> {
        let (ehdr, sections) = headers(&name, data)?;
        let phdrs: &[bald_elf_abi::Phdr] = if ehdr.e_phnum == 0 {
            &[]
        } else {
            anyhow::ensure!(
                ehdr.e_phentsize as usize == std::mem::size_of::<bald_elf_abi::Phdr>(),
                "{name}: invalid program header entry size"
            );
            cast_slice(data, ehdr.e_phoff, ehdr.e_phnum as usize, "program headers")?
        };
        security::validate(data, phdrs, ehdr, lld)
            .with_context(|| format!("{name}: invalid AArch64 PAuth property"))?;
        let versions: &[Option<&[u8]>] = storage.retain_copy_slice(parse_verdef(&name, data, sections)?);
        let versym = parse_versym(&name, data, sections)?;
        if lld {
            bald_input_policy::versions::check(&name, data, sections)?;
        }
        let library = Library { name: &name, data, ehdr, phdrs, sections, storage, versym, versions, lld };
        let mut symbols = Symbols::default();
        let mut dynamic = DynamicEntries::default();
        read_tables(sections, &FileTables { par, library }, &mut symbols, &mut dynamic)?;
        let Symbols {
            dynsym_base,
            tls_definition,
            ifunc_definition,
            common_definition,
            defs,
            variant_cc,
            strong_undefs,
        } = symbols;
        let DynamicEntries { is_pie, soname, audit, needed, refs, runpath, rpath } = dynamic;
        // With no DT_SONAME the input's linker-visible name becomes its
        // dependency identity. Direct files retain their exact path; a -l
        // search retains the requested library filename rather than the
        // filesystem path found through -L.
        let soname = soname.unwrap_or_else(|| fallback_soname.to_vec());
        let runpath = searched(runpath, rpath);
        let has_variant_cc = matches!(ehdr.e_machine, bald_elf_types::EM_AARCH64 | bald_elf_types::EM_RISCV)
            && (variant_cc || refs.iter().any(|symbol| symbol.variant_cc));
        Ok(SharedObject {
            indirect: false,
            dynsym_base,
            has_variant_cc,
            has_tls_definitions: tls_definition
                || sections.iter().any(|header| header.sh_flags & bald_elf_types::SHF_TLS != 0),
            has_ifunc_definitions: ifunc_definition,
            has_version_definitions: !versions.is_empty(),
            name,
            soname,
            is_pie,
            e_machine: ehdr.e_machine,
            elf32: ehdr.e_ident[bald_elf_types::EI_WIDENED_ELF32] == bald_elf_types::ELFCLASS32,
            big_endian: ehdr.e_ident[bald_elf_types::EI_TRANSCODED_MSB] == bald_elf_types::ELFDATA2MSB,
            e_flags: ehdr.e_flags,
            aarch64_features: property_features(data, sections, ehdr),
            sections: warnings::sections(storage, data, sections, ehdr, lld, common_definition)?,
            defs,
            extraction_resolved: Default::default(),
            strong_undefs,
            needed,
            audit,
            runpath,
            refs,
            as_needed,
            common_checked: false,
            archive_mode: None,
            rank: 0,
            grouped: false,
            copy_needed: false,
            copied_dependency: false,
        })
    }
}
/// The GNU_PROPERTY_AARCH64_FEATURE_1_AND bits of an AArch64 library's
/// property notes (any SHT_NOTE section, whatever its name); zero for other
/// machines or a library without them.
fn property_features(data: &[u8], sections: &[Shdr], ehdr: &Ehdr) -> u32 {
    if ehdr.e_machine != EM_AARCH64 {
        return 0;
    }
    let big = ehdr.e_ident[bald_elf_types::EI_TRANSCODED_MSB] == bald_elf_types::ELFDATA2MSB;
    sections
        .iter()
        .filter(|shdr| shdr.sh_type == SHT_NOTE)
        .filter_map(|shdr| {
            let start = usize::try_from(shdr.sh_offset).ok()?;
            let end = start.checked_add(usize::try_from(shdr.sh_size).ok()?)?;
            Some((data.get(start..end)?, shdr.sh_addralign))
        })
        // A corrupt note is not trusted: the library then lacks the bits.
        // AArch64 libraries are LP64 (ELFCLASS64).
        .flat_map(|(note, align)| {
            parse_gnu_properties::<false>(note, big, align, |kind| kind == GNU_PROPERTY_AARCH64_FEATURE_1_AND)
                .unwrap_or_default()
        })
        .filter(|&(kind, _)| kind == GNU_PROPERTY_AARCH64_FEATURE_1_AND)
        .fold(0, |bits, (_, value)| bits | value)
}
/// What the symbol tables of a library say.
#[derive(Default)]
struct Symbols<'link> {
    dynsym_base: usize,
    tls_definition: bool,
    ifunc_definition: bool,
    common_definition: bool,
    defs: Definitions<'link>,
    variant_cc: bool,
    strong_undefs: Vec<(&'link [u8], Option<NeededVersion<'link>>)>,
}

/// How to read a table of the file. A trait, because closures with `&mut` parameters do not translate to Lean.
trait ReadTables<'link> {
    fn symbols(&self, shdr: &Shdr, symbols: &mut Symbols<'link>, refs: &mut Vec<DsoRef<'link>>) -> Result<()>;
    fn dynamic(&self, shdr: &Shdr, dynamic: &mut DynamicEntries<'link>) -> Result<()>;
}

/// Read each symbol table and each dynamic section, in the order of the file.
fn read_tables<'link>(
    sections: &[Shdr],
    read: &impl ReadTables<'link>,
    symbols: &mut Symbols<'link>,
    dynamic: &mut DynamicEntries<'link>,
) -> Result<()> {
    for shdr in sections {
        read_table(shdr, read, symbols, dynamic)?;
    }
    Ok(())
}

fn read_table<'link>(
    shdr: &Shdr,
    read: &impl ReadTables<'link>,
    symbols: &mut Symbols<'link>,
    dynamic: &mut DynamicEntries<'link>,
) -> Result<()> {
    match shdr.sh_type {
        SHT_DYNSYM => read.symbols(shdr, symbols, &mut dynamic.refs),
        SHT_DYNAMIC => read.dynamic(shdr, dynamic),
        _ => Ok(()),
    }
}

struct FileTables<'a, 'link> {
    par: &'a Par,
    library: Library<'a, 'link>,
}

impl<'link> ReadTables<'link> for FileTables<'_, 'link> {
    fn symbols(&self, shdr: &Shdr, symbols: &mut Symbols<'link>, refs: &mut Vec<DsoRef<'link>>) -> Result<()> {
        self.library.read_symbols(self.par, shdr, symbols, refs)
    }
    fn dynamic(&self, shdr: &Shdr, dynamic: &mut DynamicEntries<'link>) -> Result<()> {
        self.library.read_dynamic(shdr, dynamic)
    }
}

/// A library while it is read: its headers and the tables of its versions.
#[derive(Clone, Copy)]
struct Library<'a, 'link> {
    name: &'a str,
    data: &'link [u8],
    ehdr: &'link Ehdr,
    phdrs: &'link [bald_elf_abi::Phdr],
    sections: &'link [Shdr],
    storage: &'link LinkStorage,
    versym: Option<&'link [u16]>,
    /// The library's own version names by index.
    versions: &'link [Option<&'link [u8]>],
    lld: bool,
}

impl<'link> Library<'_, 'link> {
    fn read_symbols(
        self,
        par: &Par,
        shdr: &Shdr,
        symbols: &mut Symbols<'link>,
        refs: &mut Vec<DsoRef<'link>>,
    ) -> Result<()> {
        let Library { name, data, ehdr, phdrs, sections, storage, versym, versions, lld } = self;
        let Tables { syms, strtab, hash } = dynsym(name, data, ehdr, sections, shdr, versym.map(<[u16]>::len), lld)?;
        let first = shdr.sh_info as usize;
        let lookup = bald_dso_gnu_hash::Lookup::new(syms, strtab, versym, versions, first, ehdr.e_machine, hash);
        // Records are filled as lookups and walks reach them (see
        // bald_dso_definitions); this pass only validates the table
        // and reads its references and flags.
        let dynsyms = Dynsyms { library: self, syms, strtab, first };
        let whole = joined(in_runs(par, syms.len(), |range| scan(range, &dynsyms)))?;
        let relro = storage.copy_slice(&relro(phdrs));
        let hashed = lookup.hashed();
        symbols.ifunc_definition |= whole.ifunc;
        symbols.common_definition |= whole.common;
        symbols.tls_definition |= whole.tls;
        symbols.strong_undefs.extend(whole.strong_undefs);
        refs.extend(whole.refs);
        symbols.defs = Definitions::lazy(par, storage, lookup, sections, relro, whole.any, whole.keys);
        symbols.dynsym_base = symbols.defs.records_base();
        // Without a covering table, and where a variant-PCS flag
        // must be read off the map's own records, build it now.
        if hashed && !whole.variant {
            return Ok(());
        }
        symbols.variant_cc = any_variant_cc(&symbols.defs);
        Ok(())
    }

    fn read_dynamic(self, shdr: &Shdr, dynamic: &mut DynamicEntries<'link>) -> Result<()> {
        let Library { name, data, sections, lld, .. } = self;
        if shdr.sh_entsize != 16 || !shdr.sh_size.is_multiple_of(16) {
            return Err(msg(format!("{name}: invalid .dynamic entry size or partial entry")));
        }
        let count = (shdr.sh_size / 16) as usize;
        let dyns: &[Dyn] =
            cast_slice(data, shdr.sh_offset, count, ".dynamic").with_context(|| format!("{name}: bad .dynamic"))?;
        let strtab = linked_strtab(data, sections, shdr, (name, ".dynamic", ".dynamic strtab"))?;
        let strtab = validate_elf_string_table(name, strtab, ".dynamic string table")?;
        for d in dyns {
            if d.d_tag == bald_elf_types::DT_NULL {
                break;
            }
            dynamic.read(name, strtab, d, lld)?;
        }
        Ok(())
    }
}
/// The folders of a DT_RUNPATH or DT_RPATH, separated by colons.
fn folders<'link>(name: &str, strtab: &'link [u8], string_offset: u64) -> Result<&'link [u8]> {
    c_str(strtab, string_offset).ok_or_else(|| {
        missing_message(format!("{name}: dynamic path string offset {string_offset} is outside .dynstr"))
    })
}
/// Add the parts of `text` between its colons, of which there is at least one.
fn put_folders<'link>(list: &mut Vec<&'link [u8]>, text: &'link [u8]) {
    let mut start = 0;
    for at in 0..text.len() {
        if text[at] == b':' {
            list.push(&text[start..at]);
            start = at + 1;
        }
    }
    list.push(&text[start..]);
}
/// As for the loader, a DT_RUNPATH makes GNU ld ignore DT_RPATH.
fn searched<'link>(runpath: Vec<&'link [u8]>, rpath: Vec<&'link [u8]>) -> Vec<&'link [u8]> {
    if runpath.is_empty() { rpath } else { runpath }
}
/// What a library's dynamic section says to a linker.
#[derive(Default)]
struct DynamicEntries<'link> {
    is_pie: bool,
    soname: Option<Vec<u8>>,
    audit: Vec<&'link [u8]>,
    needed: Vec<&'link [u8]>,
    /// The references of the symbol table and one for each needed library, in the order of the sections.
    refs: Vec<DsoRef<'link>>,
    runpath: Vec<&'link [u8]>,
    rpath: Vec<&'link [u8]>,
}

impl<'link> DynamicEntries<'link> {
    fn read(&mut self, name: &str, strtab: &'link [u8], d: &Dyn, lld: bool) -> Result<()> {
        match d.d_tag {
            bald_elf_types::DT_FLAGS_1 => {
                self.is_pie |= d.d_val & bald_elf_types::DF_1_PIE != 0;
            }
            DT_SONAME => {
                let string_offset = d.d_val;
                let value = c_str(strtab, string_offset).ok_or_else(|| {
                    missing_message(format!("{name}: DT_SONAME string offset {string_offset} is outside .dynstr"))
                })?;
                // GNU ld takes an empty DT_SONAME for none.
                if lld || !value.is_empty() {
                    self.soname = Some(value.to_vec());
                }
            }
            bald_elf_types::DT_AUDIT => {
                self.audit.push(c_str(strtab, d.d_val).ok_or_else(|| {
                    missing_message(format!("{name}: DT_AUDIT string offset {} is outside .dynstr", d.d_val))
                })?);
            }
            DT_NEEDED => {
                let string_offset = d.d_val;
                let needed_name = c_str(strtab, string_offset).ok_or_else(|| {
                    missing_message(format!("{name}: DT_NEEDED string offset {string_offset} is outside .dynstr"))
                })?;
                if !needed_name.is_empty() {
                    self.needed.push(needed_name);
                    self.refs.push(DsoRef {
                        symbol_index: 0,
                        variant_cc: false,
                        name: needed_name,
                        kind: DsoRefKind::Needed,
                        sym_type: STT_NOTYPE,
                        versioned: false,
                    });
                }
            }
            DT_RUNPATH => put_folders(&mut self.runpath, folders(name, strtab, d.d_val)?),
            DT_RPATH => put_folders(&mut self.rpath, folders(name, strtab, d.d_val)?),
            _ => {}
        }
        Ok(())
    }
}
/// A library's dynamic symbols and their names.
#[derive(Clone, Copy)]
struct Dynsyms<'a, 'link> {
    library: Library<'a, 'link>,
    syms: &'link [Sym],
    strtab: &'link [u8],
    /// The first symbol that is not local.
    first: usize,
}

/// The addresses that the loader protects after relocation, with their sizes.
fn relro(phdrs: &[bald_elf_abi::Phdr]) -> Vec<(u64, u64)> {
    (phdrs.iter()).filter(|p| p.p_type == bald_elf_types::PT_GNU_RELRO).map(|p| (p.p_vaddr, p.p_memsz)).collect()
}

fn any_variant_cc(defs: &Definitions<'_>) -> bool {
    defs.map().values().any(|symbol| symbol.variant_cc())
}

fn several_workers() -> bool {
    rayon::current_num_threads() > 1
}

/// What `scan` gives for the symbols behind the first of `count`. The symbols of a large
/// library scan in ordered runs on the pool.
fn in_runs<T: Send>(par: &Par, count: usize, scan: impl Fn(std::ops::Range<usize>) -> T + Sync + Send) -> Vec<T> {
    const RUN: usize = 4096;
    if count >= 2 * RUN && several_workers() {
        use rayon::prelude::*;
        let runs: Vec<std::ops::Range<usize>> =
            (1..count).step_by(RUN).map(|start| start..(start + RUN).min(count)).collect();
        return par.into_iter(runs).map(scan).collect();
    }
    vec![scan(1..count)]
}

/// The parts of all symbols, in order, or the first error. This is the first error of a serial scan.
fn joined<'link>(parts: Vec<Result<DynsymPart<'link>>>) -> Result<DynsymPart<'link>> {
    let mut parts = parts.into_iter();
    let Some(first) = parts.next() else { return Ok(DynsymPart::new(KeyListBuilder::with_capacity(0))) };
    let mut whole = first?;
    for part in parts {
        whole.append(part?);
    }
    Ok(whole)
}

/// How to read symbol `i`.
trait ReadSymbol<'link> {
    fn read(&self, i: usize, part: &mut DynsymPart<'link>) -> Result<()>;
}

impl<'link> ReadSymbol<'link> for Dynsyms<'_, 'link> {
    #[inline(always)]
    fn read(&self, i: usize, part: &mut DynsymPart<'link>) -> Result<()> {
        self.symbol(i, &self.syms[i], part)
    }
}

/// What the symbols in `range` contribute.
fn scan<'link>(range: std::ops::Range<usize>, symbols: &Dynsyms<'_, 'link>) -> Result<DynsymPart<'link>> {
    let versioned = symbols.library.versym.is_some() && !symbols.library.versions.is_empty();
    let total = symbols.syms.len().saturating_sub(1);
    let keys = KeyListBuilder::for_run(range.len(), total, symbols.strtab.len(), versioned);
    let mut part = DynsymPart::new(keys);
    scan_into(range, symbols, &mut part)?;
    Ok(part)
}

fn scan_into<'link>(
    range: std::ops::Range<usize>,
    symbols: &impl ReadSymbol<'link>,
    part: &mut DynsymPart<'link>,
) -> Result<()> {
    for i in range {
        symbols.read(i, part)?;
    }
    Ok(())
}

impl<'link> Dynsyms<'_, 'link> {
    #[inline(always)]
    fn symbol(&self, i: usize, sym: &Sym, part: &mut DynsymPart<'link>) -> Result<()> {
        let Library { name, data, ehdr, sections, storage, versym, versions, lld, .. } = self.library;
        // GNU ld and LLD read a library's symbols from sh_info on. SPARC application-register
        // reservations are ABI metadata, even though their symbols have SHN_UNDEF.
        let reservation = ehdr.e_machine == bald_elf_types::EM_SPARCV9 && sym.sym_type() == 13;
        if i < self.first || reservation {
            return Ok(());
        }
        if sym.binding() == STB_LOCAL {
            if lld {
                return Err(msg(format!("{name}: local symbol {i} found in the global part of .dynsym")));
            }
            return Ok(());
        }
        if matches!(sym.st_other & 3, 1 | 2) {
            return Ok(());
        }
        let name_offset = sym.st_name;
        let nm = c_str(self.strtab, name_offset as u64).ok_or_else(|| {
            missing_message(format!("{name}: dynsym name offset {name_offset} is outside its string table"))
        })?;
        if nm.is_empty() {
            return Ok(());
        }
        if sym.is_undef() {
            let index = versym.and_then(|v| v.get(i).copied()).map_or(0, |raw| raw & !VERSYM_HIDDEN);
            let version = if index > VER_NDX_GLOBAL {
                if part.verneed_names.is_none() {
                    part.verneed_names = Some(parse_verneed(data, sections));
                }
                let names = part.verneed_names.as_deref().unwrap_or_default();
                // LLD refuses only an index past them all.
                let gap = lld && names.len() > usize::from(index);
                let need = names.get(usize::from(index)).copied().flatten();
                Some(need.or_else(|| gap.then(Default::default)).ok_or_else(|| {
                    missing_message(format!(
                        "{name}: undefined `{}` uses version index {index} with no version need",
                        String::from_utf8_lossy(nm)
                    ))
                })?)
            } else {
                None
            };
            if sym.binding() != STB_WEAK {
                part.strong_undefs.push((nm, version));
            }
            part.refs.push(DsoRef {
                symbol_index: i as u32,
                variant_cc: sym.st_other & 0x80 != 0,
                name: version.map_or(nm, |v| versioned_reference(storage, nm, v.name)),
                kind: if sym.binding() == STB_WEAK { DsoRefKind::Weak } else { DsoRefKind::Strong },
                sym_type: sym.sym_type(),
                versioned: index > VER_NDX_GLOBAL,
            });
            return Ok(());
        }
        part.ifunc |= sym.sym_type() == STT_GNU_IFUNC;
        part.common |= sym.is_common();
        part.tls |= sym.sym_type() == STT_TLS;
        // versym index: strip the hidden bit; a hidden entry
        // is a non-default (compat) version, not the default
        // this name should bind to. Index 0/1 = unversioned.
        let raw = versym.and_then(|v| v.get(i).copied()).unwrap_or(0);
        let hidden = raw & VERSYM_HIDDEN != 0;
        let vndx = raw & !VERSYM_HIDDEN;
        if lld && vndx == 0 && versym.is_some() {
            return Err(msg(format!(
                "{name}: version definition index 0 for symbol {} is out of bounds",
                String::from_utf8_lossy(nm)
            )));
        }
        let version = if vndx > VER_NDX_GLOBAL {
            Some(versions.get(usize::from(vndx)).copied().flatten().ok_or_else(|| {
                missing_message(format!(
                    "{name}: dynsym definition `{}` uses version index {vndx} with no version definition",
                    String::from_utf8_lossy(nm)
                ))
            })?)
        } else {
            None
        };
        // A hidden versym is a non-default compatibility
        // definition (`name@VERSION`): the map holds it only
        // under its explicit versioned name.
        let held = !hidden || version.is_some();
        part.keys.push(nm, i, hidden, version);
        part.any |= held;
        part.variant |= held && sym.st_other & 0x80 != 0;
        Ok(())
    }
}

/// Build `name@version` in the link arena. Retaining a separate Vec
/// for every versioned import would also keep its allocation alive.
#[inline(always)]
fn versioned_reference<'link>(storage: &'link LinkStorage, name: &[u8], version: &[u8]) -> &'link [u8] {
    // The fill leaves the separator in place between the two copies.
    let dst = storage.slice(name.len() + 1 + version.len(), b'@');
    let (base, suffix) = dst.split_at_mut(name.len());
    base.copy_from_slice(name);
    suffix[1..].copy_from_slice(version);
    dst
}

/// What one run of a library's dynamic symbols contributes, in symbol order.
struct DynsymPart<'link> {
    keys: KeyListBuilder<'link>,
    refs: Vec<DsoRef<'link>>,
    strong_undefs: Vec<(&'link [u8], Option<NeededVersion<'link>>)>,
    /// The versions references ask for, read once one does.
    verneed_names: Option<Versions<NeededVersion<'link>>>,
    any: bool,
    variant: bool,
    ifunc: bool,
    common: bool,
    tls: bool,
}

impl<'link> DynsymPart<'link> {
    /// Add the part of the symbols behind these.
    fn append(&mut self, later: Self) {
        self.keys.append(later.keys);
        self.refs.extend(later.refs);
        self.strong_undefs.extend(later.strong_undefs);
        self.any |= later.any;
        self.variant |= later.variant;
        self.ifunc |= later.ifunc;
        self.common |= later.common;
        self.tls |= later.tls;
    }

    fn new(keys: KeyListBuilder<'link>) -> Self {
        DynsymPart {
            keys,
            refs: Vec::new(),
            strong_undefs: Vec::new(),
            verneed_names: None,
            any: false,
            variant: false,
            ifunc: false,
            common: false,
            tls: false,
        }
    }
}

#[test]
fn colons_separate_folders() {
    for text in ["", ":", "/a", "/a:/b", ":/a::/b:"] {
        let mut list = vec![b"kept".as_slice()];
        put_folders(&mut list, text.as_bytes());
        let parts: Vec<&[u8]> = text.as_bytes().split(|&byte| byte == b':').collect();
        assert_eq!(list[1..], parts);
    }
}
