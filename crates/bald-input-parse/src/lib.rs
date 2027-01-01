use anyhow::Result;
use bald_elf_abi::Shdr;
use bald_elf_types::{EI_OSABI, EI_TRANSCODED_MSB, EI_WIDENED_ELF32, ELFCLASS32, ELFDATA2MSB, ELFOSABI_GNU};
use bald_error::implementation::{anyhow_context_message as context_error, literal, message as msg};
use bald_input_cache_format::{CachedTables, Key};
use bald_input_cache_state::{CacheRead, CacheRecorder};
use bald_input_cache_store::{ParsedFileRecord, lookup, record};
use bald_input_fingerprint::probe_hash;
use bald_input_name::{NameHashKeys, c_str};
use bald_input_parse_groups::{Object, comdat_tables, hash_globals};
use bald_input_parse_tables::{
    Headers, Policy, SymbolTables, Walk, name_at, parse_headers, scan_sections, symbol_tables,
};
use bald_input_scan::is_bitcode;
use bald_input_storage::LinkStorage;
use bald_input_types::{CacheRecordId, GsymMeta, ObjectFile, SectionNameLength};
#[derive(Clone, Copy, PartialEq, Eq)]
enum LtoPolicy {
    Probe,
    RejectSlim,
    AllowSlim,
}
#[derive(Clone, Copy)]
struct ParseOptions<'link> {
    lld: bool,
    cache: CacheRecorder<'link>,
    lto: LtoPolicy,
    cache_key: Option<Key<'link>>,
    prehashed_globals: Option<&'link [GsymMeta]>,
}
#[derive(Clone, Copy)]
struct CacheLookup<'link> {
    tables: Option<CachedTables<'link>>,
    probe: u64,
}
fn require_object<'link>(parsed: Option<&'link mut ObjectFile<'link>>) -> Result<&'link mut ObjectFile<'link>> {
    parsed.ok_or_else(|| literal("object parsing unexpectedly stopped at the LTO probe"))
}
fn reject_slim_lto(
    storage: &LinkStorage,
    name: &str,
    symbols: SymbolTables<'_>,
    has_lto: bool,
    allow_slim_lto: bool,
) -> Result<()> {
    // Fat LTO lacks this marker and remains linkable through its machine-code sections.
    if !allow_slim_lto
        && has_lto
        && symbols.symbols.iter().any(|s| c_str(symbols.strtab, s.st_name) == b"__gnu_lto_slim")
        && !storage.relocatable_lto_allowed()
    {
        return Err(msg(format!(
            "{name}: GCC LTO object with no machine code (slim LTO), which only GCC's \
             liblto_plugin.so can compile; link with gcc, or recompile with -ffat-lto-objects"
        )));
    }
    Ok(())
}
/// A file with only local symbols has no global names to cache, but
/// an incremental link still needs its placement and patch proof.
fn usable_cache_key<'link>(options: ParseOptions<'link>, symbols: SymbolTables<'link>) -> Option<Key<'link>> {
    options.cache_key.filter(|_| {
        symbols.symbols.len() > symbols.first_global
            || (!symbols.symbols.is_empty() && bald_input_cache_state::incremental_enabled(options.cache.read()))
    })
}
#[inline(always)]
fn lookup_cache<'link>(
    cache_session: CacheRead<'link>,
    headers: Headers<'link>,
    symbols: SymbolTables<'link>,
    cache_key: Option<Key<'link>>,
) -> CacheLookup<'link> {
    // Validated name/COMDAT hashes skip c_str_hash2; both paths record teardown refresh tables.
    let mut tables = None;
    let mut probe = 0u64;
    if let Some(key) = cache_key {
        // Pin every symtab st_name and the section-name table, covering cached
        // name lengths by content rather than just mtime.
        probe = probe_hash(bytemuck::cast_slice(symbols.symbols)) ^ probe_hash(headers.shstrtab).rotate_left(1);
        tables = lookup(
            cache_session,
            key,
            headers.data.len() as u64,
            symbols.symbols,
            symbols.first_global,
            (symbols.strtab.len() as u64, |s| s.st_name),
            probe,
        );
    }
    CacheLookup { tables, probe }
}
fn cached_signatures<'link>(lookup: CacheLookup<'link>) -> Option<&'link [GsymMeta]> {
    lookup.tables.map(|tables| tables.comdat_signatures)
}
/// Whether the only global is a function that nothing else in the file uses.
fn standalone<'link>(
    symbols: SymbolTables<'link>,
    headers: Headers<'link>,
    lengths: &[SectionNameLength],
    row: GsymMeta,
) -> bool {
    let symbol = symbols.symbols[symbols.first_global];
    headers.ehdr.e_machine == bald_elf_types::EM_X86_64
        && bald_input_facts::symbol_features::standalone_function(
            &symbol,
            name_at(symbols.strtab, symbol.st_name).get(..row.len as usize).unwrap_or_default(),
            headers.sections,
            |i, s| match lengths[i].get() {
                Some(len) => name_at(headers.shstrtab, s.sh_name).get(..len).unwrap_or_default(),
                None => c_str(headers.shstrtab, s.sh_name),
            },
        )
}
/// Hash the name of each global.
fn fresh_metadata<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    name_hash_keys: &NameHashKeys,
    symbols: SymbolTables<'link>,
    headers: Option<(Headers<'link>, &[SectionNameLength])>,
) -> &'link [GsymMeta] {
    let globals = &symbols.symbols[symbols.first_global..];
    let rows = storage.slice_zeroed::<GsymMeta>(globals.len());
    hash_globals(par, name_hash_keys, symbols.strtab, globals, rows);
    if globals.len() == 1
        && let Some((headers, lengths)) = headers
        && standalone(symbols, headers, lengths, rows[0])
    {
        rows[0].flags |= GsymMeta::STANDALONE_FUNCTION;
    }
    rows
}
#[inline(always)]
fn global_symbol_metadata<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    name_hash_keys: &NameHashKeys,
    symbols: SymbolTables<'link>,
    lookup: CacheLookup<'link>,
    headers: Option<(Headers<'link>, &[SectionNameLength])>,
    prehashed_globals: Option<&'link [GsymMeta]>,
) -> &'link [GsymMeta] {
    if symbols.symbols.len() <= symbols.first_global {
        return &[];
    }
    let nglobals = symbols.symbols.len() - symbols.first_global;
    // The symbol walk saw every type: only a table holding an ifunc needs
    // another pass to find a defined global one.
    if symbols.symbol_features.observed_ifunc() {
        storage.note_ifunc_definitions(&symbols.symbols[symbols.first_global..]);
    }
    if let Some(tables) = lookup.tables {
        return tables.globals;
    }
    // An archive scan measured the raw names, before lld renamed references.
    if let Some(metadata) = prehashed_globals
        && !symbols.renamed_references
        && metadata.len() == nglobals
    {
        return metadata;
    }
    fresh_metadata(par, storage, name_hash_keys, symbols, headers)
}
#[inline(always)]
fn class_of(classify: &bald_input_policy::NameClassifier, name: &[u8]) -> u32 {
    classify.0(name)
}
/// Classify defined globals under the version script while names are cached, avoiding later name reads.
/// Empty without a classifier.
fn version_codes<'link>(storage: &'link LinkStorage, symbols: SymbolTables<'link>, meta: &[GsymMeta]) -> &'link [u32] {
    // Records with versioned spellings use full classification at emission;
    // preparing unused codes here only duplicates that work.
    if symbols.versioned_globals {
        return &[];
    }
    let Some(classify) = storage.name_classifier() else {
        return &[];
    };
    let globals = &symbols.symbols[symbols.first_global.min(symbols.symbols.len())..];
    if globals.is_empty() || meta.len() != globals.len() {
        return &[];
    }
    let codes = storage.slice_zeroed::<u32>(globals.len());
    for (i, symbol) in globals.iter().enumerate() {
        if symbol.st_shndx == bald_elf_types::SHN_UNDEF || meta[i].len == 0 {
            continue;
        }
        let len = meta[i].len as usize;
        if let Some(name) = symbols.strtab.get(symbol.st_name as usize..).and_then(|names| names.get(..len)) {
            codes[i] = class_of(classify, name);
        }
    }
    codes
}
/// The tables that a relink cache keeps besides the file.
struct Recorded<'a> {
    globals: &'a [GsymMeta],
    signatures: &'a [GsymMeta],
    name_lengths: &'a [SectionNameLength],
}
#[inline(always)]
fn record_tables<'link>(
    cache: CacheRecorder<'link>,
    key: Option<Key<'link>>,
    headers: Headers<'link>,
    symbols: SymbolTables<'link>,
    lookup: CacheLookup<'link>,
    tables: Recorded<'link>,
) -> Option<CacheRecordId> {
    let file = ParsedFileRecord {
        key: key?,
        data: headers.data,
        nsyms: symbols.symbols.len() as u32,
        first_global: symbols.first_global as u32,
        strtab_len: symbols.strtab.len() as u64,
        symtab_hash: lookup.probe,
        meta: tables.globals,
        sig: tables.signatures,
        seclens: tables.name_lengths,
        hit: lookup.tables.is_some(),
    };
    record(cache, &file)
}
#[inline(always)]
fn section_sizes<'link>(
    storage: &'link LinkStorage,
    sections: &[Shdr],
) -> bald_input_facts::section_sizes::SectionSizes<'link> {
    bald_input_facts::section_sizes::SectionSizes::record(sections, storage.slice(sections.len(), 0u16))
}
/// Parse an object, or return `None` at the LTO probe.
#[inline(always)]
fn object_file<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    name: &'link str,
    data: &'link [u8],
    options: ParseOptions<'link>,
) -> Result<Option<ObjectFile<'link>>> {
    if bald_input_storage::is_missing_thin_member(data) {
        anyhow::bail!("error opening thin archive member: No such file or directory");
    }
    let name_hash_keys = storage.name_hash().keys();
    let mut headers = parse_headers(par, storage, name, data)?;
    // No alignment is left to repair after the walk.
    let policy = Policy { lld: options.lld, probe_lto: options.lto == LtoPolicy::Probe };
    let Walk::Object(mut scan) = scan_sections(storage, name, &mut headers, policy)? else {
        return Ok(None);
    };
    if options.lld && scan.symtab.is_none() {
        bald_input_policy::missing_symtab(name, headers.sections)?;
    }
    let symbols = symbol_tables(par, storage, name, headers, &scan, options.lld, options.prehashed_globals)?;
    reject_slim_lto(storage, name, symbols, scan.has_lto, options.lto == LtoPolicy::AllowSlim)?;
    let bald_input_relocations::Parsed { relas, alloc_rela_count, lazy: lazy_relas, allocated_ordered } = {
        bald_input_relocations::parse_with_mode(
            par,
            storage,
            name,
            headers.data,
            headers.sections,
            (symbols.symbols.len(), scan.symtab),
            scan.relocation_tables,
            options.lld,
        )
    }?;
    scan.section_features.note_ordered_relocations(allocated_ordered);
    let decompressed = bald_input_decompress::sections::parse_for_link(
        par,
        storage,
        name,
        bald_input_decompress::sections::Inputs {
            data: headers.data,
            headers: headers.sections,
            names: headers.shstrtab,
            elf32: headers.ehdr.e_ident[EI_WIDENED_ELF32] == ELFCLASS32,
            lld: options.lld,
            has_rewrites: scan.has_rewrites,
        },
        options.lto == LtoPolicy::Probe,
    )?;
    let cache_key = usable_cache_key(options, symbols);
    let lookup = lookup_cache(options.cache.read(), headers, symbols, cache_key);
    let lengths = options.cache.is_enabled().then_some((headers, scan.names.lengths()));
    let gsym_meta =
        global_symbol_metadata(par, storage, name_hash_keys, symbols, lookup, lengths, options.prehashed_globals);
    let version_codes = version_codes(storage, symbols, gsym_meta);
    let cached = cached_signatures(lookup);
    let object = Object { storage, keys: name_hash_keys, name, headers, symbols, globals: gsym_meta, cached };
    let comdats = comdat_tables(&object, &scan.groups, options.cache_key.is_some())?;
    // Measured by the section walk; a relink cache's lengths are the same.
    let sec_name_lens = scan.names.lengths();
    let bald_input_section_classify::Classified { classes, hints, link_order_sections, summary } =
        bald_input_section_classify::classify_object(
            par,
            storage,
            bald_input_section_classify::Object {
                name,
                names: scan.names,
                e_machine: headers.ehdr.e_machine,
                lld: options.lld,
                has_rewrites: scan.has_rewrites,
                relas,
                lazy_relas,
            },
        )?;
    let name_flags = bald_section_class::features::NameFlags::new(headers.ehdr.e_ident[EI_OSABI] == ELFOSABI_GNU)
        .with_crel(scan.has_crel)
        .with_gnu_warnings(scan.may_have_gnu_warning)
        .with_gcc_ir(scan.has_lto)
        .union(summary.name_flags);
    let comdat_bytes = bald_input_groups::comdat_group_bytes(storage, headers.sections, classes, comdats.groups);
    let recorded = Recorded { globals: gsym_meta, signatures: comdats.signatures, name_lengths: sec_name_lens };
    let cache_record = record_tables(options.cache, cache_key, headers, symbols, lookup, recorded);
    Ok(Some(ObjectFile {
        name,
        cache_record,
        data: headers.data,
        e_machine: headers.ehdr.e_machine,
        elf32: headers.ehdr.e_ident[EI_WIDENED_ELF32] == ELFCLASS32,
        big_endian: headers.ehdr.e_ident[EI_TRANSCODED_MSB] == ELFDATA2MSB,
        e_flags: headers.ehdr.e_flags,
        origin: bald_input_origin::Origin::default().with_native(storage.has_native_name(name)),
        name_flags,
        section_features: scan.section_features.with_large_common(symbols.has_large_common),
        common_storage: None,
        has_deplibs: scan.has_deplibs,
        attributes_section: scan.attributes_section,
        sections: headers.sections,
        section_sizes: section_sizes(storage, headers.sections),
        shstrtab: headers.shstrtab,
        symbols: symbols.symbols,
        strtab: symbols.strtab,
        shndx_ext: symbols.shndx_ext,
        first_global: symbols.first_global,
        relas,
        lazy_relas,
        storage,
        local_frames: None,
        alloc_rela_count,
        comdat_groups: comdats.groups,
        comdat_order: comdats.order,
        comdat_offsets: comdats.offsets,
        comdat_bytes,
        gsym_meta,
        sec_name_lens,
        sec_class: classes,
        copied_bytes: summary.copied_bytes,
        merge_bytes: summary.merge_bytes,
        symbol_features: symbols
            .symbol_features
            .with_tls_sections(scan.name_facts.has_tls())
            .with_purecode_sections(scan.name_facts.has_purecode()),
        has_merge_symbol: symbols.has_merge_symbol,
        may_have_link_order: summary.may_have_link_order,
        unknown_alloc_type: summary.unknown_alloc_type,
        nonalloc_relocations: summary.nonalloc_relocations,
        link_order_sections,
        version_codes,
        place_hints: hints,
        versioned_globals: symbols.versioned_globals,
        decompressed,
    }))
}
/// The parsed object in the arena, where the rest of the link borrows it.
fn object_parse_impl<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    name: &'link str,
    data: &'link [u8],
    options: ParseOptions<'link>,
) -> Result<Option<&'link mut ObjectFile<'link>>> {
    Ok(object_file(par, storage, name, data, options)?.map(|mut object| {
        if options.lld && storage.gc_names_enabled() {
            object.local_frames = split_local_frames(&object);
        }
        storage.boxed_no_drop(object)
    }))
}
/// Parse an object during expansion, where a linker plugin may claim LTO
/// input. A file with GCC host or offload IR returns `None` and stays raw
/// for the claim pass. One section walk decides both.
pub fn parse_object_or_lto<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    cache_session: CacheRecorder<'link>,
    name: &'link str,
    data: &'link [u8],
    cache_key: Option<Key<'link>>,
) -> Result<Option<&'link mut ObjectFile<'link>>> {
    if is_bitcode(data) {
        return Ok(None);
    }
    let options = ParseOptions {
        lld: storage.lld_input_validation(),
        cache: cache_session,
        lto: LtoPolicy::Probe,
        cache_key,
        prehashed_globals: None,
    };
    object_parse_impl(par, storage, name, data, options)
        .map_err(|e| context_error(e, format!("failed to parse {name}")))
}
/// Borrow object content in place, including 2-aligned archive members;
/// align only structural tables via `aligned_slice`.
pub fn parse_object<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    name: &'link str,
    data: &'link [u8],
) -> Result<&'link mut ObjectFile<'link>> {
    parse_non_lto(par, storage, name, data, None)
}
fn parse_non_lto<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    name: &'link str,
    data: &'link [u8],
    prehashed_globals: Option<&'link [GsymMeta]>,
) -> Result<&'link mut ObjectFile<'link>> {
    // Diagnose bitcode that no linker plugin consumed.
    if is_bitcode(data) {
        return Err(bald_error::unsupported(format!(
            "{name}: LLVM bitcode (LTO) object, but no linker plugin claimed it. \
             Pass -plugin <LLVMgold.so|liblto_plugin.so>, or recompile without \
             -flto / with -ffat-lto-objects"
        )));
    }
    let options = ParseOptions {
        lld: storage.lld_input_validation(),
        cache: CacheRecorder::disabled(),
        lto: LtoPolicy::RejectSlim,
        cache_key: None,
        prehashed_globals,
    };
    object_parse_impl(par, storage, name, data, options)
        .and_then(require_object)
        .map_err(|e| context_error(e, format!("failed to parse {name}")))
}
/// Parse the slim LTO object emitted by GCC's plugin for a relocatable link.
/// It is safe only as input to Bald's `-r` writer, which preserves its IR
/// sections for a later final LTO link instead of treating them as machine
/// code.
pub fn parse_relocatable_lto_object<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    name: &'link str,
    data: &'link [u8],
) -> Result<&'link mut ObjectFile<'link>> {
    let options = ParseOptions {
        lld: storage.lld_input_validation(),
        cache: CacheRecorder::disabled(),
        lto: LtoPolicy::AllowSlim,
        cache_key: None,
        prehashed_globals: None,
    };
    object_parse_impl(par, storage, name, data, options)
        .and_then(require_object)
        .map_err(|e| context_error(e, format!("failed to parse relocatable LTO output {name}")))
}
pub fn parse_object_prehashed<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    name: &'link str,
    data: &'link [u8],
    globals: &'link [GsymMeta],
) -> Result<&'link mut ObjectFile<'link>> {
    parse_non_lto(par, storage, name, data, Some(globals))
}

/// Split the common unwind input once for GC, ICF, relocation scanning and layout.
/// Any unsupported or malformed record leaves the whole section to the
/// usual readers, including their diagnostic ordering.
fn split_local_frames<'link>(obj: &ObjectFile<'link>) -> Option<&'link bald_input_types::LocalFrames<'link>> {
    use bald_eh_frame_read::{
        Entry::Record,
        Format::Dwarf32,
        augmentation::{AugmentationScan, fde_encoding},
    };
    use bald_elf_types::{EM_AARCH64, EM_X86_64, R_AARCH64_PREL32, R_X86_64_PC32, SHN_XINDEX};
    if obj.alloc_rela_count < 16 || obj.big_endian || obj.elf32 {
        return None;
    }
    let kind = match obj.e_machine {
        EM_X86_64 => R_X86_64_PC32,
        EM_AARCH64 => R_AARCH64_PREL32,
        _ => return None,
    };
    let section =
        obj.sec_class.iter().position(|class| class.alloc() && matches!(class.gc_name(), Some((_, true, _))))?;
    // Allocated relocation tables are eager even when the file has lazy
    // debug relocations. GC still checks the maxima for deferred tables.
    let relas = obj.relas.get(section);
    let data = obj.section_bytes(section).ok()?;
    if data.len() > u32::MAX as usize || relas.len() < 4 {
        return None;
    }
    let mut records = bald_eh_frame_read::records(data, bald_eh_frame_read::Endian::Little);
    let Record(cie) = records.next()?.ok()? else { return None };
    if !cie.is_cie()
        || cie.format() != Dwarf32
        || fde_encoding(cie.bytes(), 8, AugmentationScan::UntilFirstR).ok() != Some(0x1b)
    {
        return None;
    }
    let mut bounds = (0, 0);
    let mut rows = Vec::with_capacity(relas.len().min(data.len() / 16));
    for r in *relas {
        let Record(fde) = records.next()?.ok()? else { return None };
        // Check the back pointer, PC-relative start and nonzero range.
        // Exactly one row per FDE leaves no other field relocated.
        if fde.format() != Dwarf32
            || fde.id() != fde.id_offset() as u64
            || fde.total_len() < 16
            || r.r_offset != fde.offset() as u64 + 8
            || r.rtype() != kind
            || r.sym() as usize >= obj.first_global
            || fde.bytes()[12..16] == [0; 4]
        {
            return None;
        }
        let symbol = r.sym() as usize;
        let sym = obj.symbols.get(symbol)?;
        if sym.st_shndx == SHN_XINDEX || sym.st_value.wrapping_add(r.r_addend as u64) != 0 {
            return None;
        }
        let target = obj.sym_real_section(symbol)?;
        if target.index() >= obj.sections.len() {
            return None;
        }
        rows.push((target.get(), fde.end() as u32));
        bounds = (bounds.0.max(r.sym()), bounds.1.max(r.r_offset));
    }
    if records.next().is_some() {
        return None;
    }
    Some(bald_input_types::LocalFrames::record(obj, section, data, kind, cie.end() as u32, bounds, &rows))
}
