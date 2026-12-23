use anyhow::Result;
use bald_elf_abi::{Shdr, Sym};
use bald_elf_types::{
    EI_OSABI, EI_TRANSCODED_MSB, EI_WIDENED_ELF32, ELFCLASS32, ELFDATA2MSB, ELFOSABI_GNU, GRP_COMDAT, SHN_XINDEX,
    STT_SECTION,
};
use bald_error::implementation::{anyhow_context_message as context_error, literal, message as msg};
use bald_input_cache_format::Key;
use bald_input_cache_state::{CacheRead, CacheRecorder};
use bald_input_cache_store::{CachedParseTables, ParsedFileRecord, lookup, record};
use bald_input_fingerprint::probe_hash;
use bald_input_name::{NameHashKeys, c_str, c_str_hash2};
use bald_input_parse_tables::{
    Headers, Policy, SectionScan, SymbolTables, Walk, name_at, parse_headers, scan_sections, symbol_tables,
};
use bald_input_scan::is_bitcode;
use bald_input_storage::LinkStorage;
use bald_input_types::{
    COMDAT_OFFSETS_ZERO, CacheRecordId, ComdatGroup, ComdatGroupId, GsymMeta, NAME_SHARDS, ObjectFile, SectionId,
    SectionNameLength, aligned_slice,
};
use std::mem::size_of;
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
    tables: Option<CachedParseTables<'link>>,
    probe: u64,
}
struct ComdatTables<'link> {
    groups: &'link [ComdatGroup<'link>],
    order: &'link [ComdatGroupId],
    offsets: &'link [u32; NAME_SHARDS + 1],
    signatures: &'link [GsymMeta],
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
// Most objects already run in parallel. Split an unusually large symbol
// table as well, keeping each hash beside the symbol that produced it.
fn hash_globals(par: &bald_par::Par, keys: &NameHashKeys, names: &[u8], globals: &[Sym], rows: &mut [GsymMeta]) {
    if globals.len() > 8_192 {
        let mid = globals.len() / 2;
        let (left, right) = rows.split_at_mut(mid);
        par.join(
            |par| hash_globals(par, keys, names, &globals[..mid], left),
            |par| hash_globals(par, keys, names, &globals[mid..], right),
        );
        return;
    }
    for (row, sym) in rows.iter_mut().zip(globals) {
        let (nm, h, c) = c_str_hash2(keys, names, sym.st_name);
        *row = GsymMeta {
            len: nm.len() as u32,
            flags: GsymMeta::replace_flags(u32::from(sym.st_shndx), sym.st_info, sym.st_other),
            h,
            c,
        };
    }
}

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
    let prehashed_globals = prehashed_globals.filter(|_| !symbols.renamed_references);
    if let Some(metadata) = prehashed_globals.filter(|metadata| metadata.len() == nglobals) {
        return metadata;
    }
    let m = storage.with_arena(|arena| arena.slice_zeroed::<GsymMeta>(nglobals));
    hash_globals(par, name_hash_keys, symbols.strtab, &symbols.symbols[symbols.first_global..], m);
    if let [row] = &mut m[..]
        && let Some((headers, lengths)) = headers
        && headers.ehdr.e_machine == bald_elf_types::EM_X86_64
        && let sym = symbols.symbols[symbols.first_global]
        && bald_input_facts::symbol_features::standalone_function(
            &sym,
            name_at(symbols.strtab, sym.st_name).get(..row.len as usize).unwrap_or_default(),
            headers.sections,
            |i, s| match lengths[i].get() {
                Some(len) => name_at(headers.shstrtab, s.sh_name).get(..len).unwrap_or_default(),
                None => c_str(headers.shstrtab, s.sh_name),
            },
        )
    {
        row.flags |= GsymMeta::STANDALONE_FUNCTION;
    }
    m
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
    let codes = storage.with_arena(|arena| arena.slice_zeroed::<u32>(globals.len()));
    for ((code, symbol), meta) in codes.iter_mut().zip(globals).zip(meta) {
        if symbol.st_shndx == bald_elf_types::SHN_UNDEF || meta.len == 0 {
            continue;
        }
        let start = symbol.st_name as usize;
        if let Some(name) = symbols.strtab.get(start..start + meta.len as usize) {
            *code = classify(name);
        }
    }
    codes
}
#[inline]
fn group_bytes(data: &[u8], offset: u64, count: usize) -> Option<&[u8]> {
    let offset = usize::try_from(offset).ok()?;
    let end = bald_binary_read::array_end(data, offset, count, size_of::<u32>())?;
    Some(&data[offset..end])
}

/// One aligned buffer for every group table that cannot be borrowed as
/// `u32`s (members of 2-aligned archives), instead of one arena copy each.
fn group_spill<'link>(storage: &'link LinkStorage, headers: Headers<'link>, groups: &[SectionId]) -> &'link mut [u32] {
    let words = groups
        .iter()
        .filter_map(|gsec| {
            let shdr = &headers.sections[gsec.index()];
            let count = (shdr.sh_size / 4) as usize;
            group_bytes(headers.data, shdr.sh_offset, count)
                .filter(|bytes| !bytes.as_ptr().cast::<u32>().is_aligned())
                .map(|_| count)
        })
        .sum::<usize>();
    if words == 0 {
        return &mut [];
    }
    storage.with_arena(|arena| arena.slice_zeroed::<u32>(words))
}

#[expect(clippy::too_many_arguments, reason = "COMDAT parsing needs nine independent table views and policies")]
fn parse_comdat_tables<'link>(
    storage: &'link LinkStorage,
    name_hash_keys: &NameHashKeys,
    name: &str,
    headers: Headers<'link>,
    scan: &SectionScan<'link>,
    symbols: SymbolTables<'link>,
    globals: &'link [GsymMeta],
    lookup: CacheLookup<'link>,
    record_signatures: bool,
) -> Result<ComdatTables<'link>> {
    if scan.groups.is_empty() {
        return Ok(ComdatTables { groups: &[], order: &[], offsets: &COMDAT_OFFSETS_ZERO, signatures: &[] });
    }
    // The signature copy exists only for the relink cache's record.
    let signature_rows = usize::from(record_signatures) * scan.groups.len();
    let (out, sig_out) = storage.with_arena(|arena| {
        (arena.slice(scan.groups.len(), ComdatGroup::default()), arena.slice_zeroed::<GsymMeta>(signature_rows))
    });
    let cached_sigs = lookup.tables.map(|tables| tables.comdat_signatures);
    let mut spill = group_spill(storage, headers, &scan.groups);
    let mut shard_counts = [0u32; NAME_SHARDS];
    let mut n = 0usize;
    for &gsec in &scan.groups {
        let shdr = &headers.sections[gsec.index()];
        let count = (shdr.sh_size / 4) as usize;
        let content = match group_bytes(headers.data, shdr.sh_offset, count) {
            Some(bytes) if !bytes.as_ptr().cast::<u32>().is_aligned() && spill.len() >= count => {
                let (copy, rest) = std::mem::take(&mut spill).split_at_mut(count);
                spill = rest;
                bytemuck::cast_slice_mut::<u32, u8>(copy).copy_from_slice(bytes);
                &*copy
            }
            _ => aligned_slice::<u32>(storage, headers.data, shdr.sh_offset, count, "section group")
                .map_err(|e| context_error(e, format!("{name}: bad section group")))?,
        };
        if storage.lld_input_validation() {
            bald_input_groups::check(name, gsec.index(), (shdr.sh_entsize, shdr.sh_size), content.first().copied())?;
        }
        let Some((&flags, members)) = content.split_first() else {
            continue;
        };
        let last = headers.sections.len() - 1;
        if members.iter().any(|&m| m.wrapping_sub(1) as usize >= last) {
            return Err(msg(format!("{name}: section group references a missing section")));
        }
        let sig_idx = shdr.sh_info as usize;
        if sig_idx >= symbols.symbols.len() {
            return Err(msg(format!("{name}: group signature symbol index out of range")));
        }
        let st_name = symbols.symbols[sig_idx].st_name as usize;
        if st_name >= symbols.strtab.len() {
            return Err(msg(format!("{name}: group signature name offset out of range")));
        }
        // Cached row n is emitted group n: validated input bytes determine that order.
        let known = cached_sigs
            .and_then(|s| s.get(n))
            .copied()
            .or_else(|| (sig_idx >= symbols.first_global).then(|| globals[sig_idx - symbols.first_global]));
        let (sig, hash, confirm) = known
            .and_then(|GsymMeta { len, h, c, .. }| {
                symbols.strtab.get(st_name..).and_then(|rest| rest.get(..len as usize)).map(|sig| (sig, h, c))
            })
            .unwrap_or_else(|| {
                // An unnamed section symbol stands for its section's name,
                // as lld reads old gold `-r` output.
                let symbol = &symbols.symbols[sig_idx];
                let ext = symbols.shndx_ext.get(sig_idx).filter(|_| symbol.st_shndx == SHN_XINDEX);
                let shndx = ext.map_or(usize::from(symbol.st_shndx), |&index| index as usize);
                let unnamed = symbol.sym_type() == STT_SECTION && symbols.strtab[st_name] == 0;
                match headers.sections.get(shndx).filter(|_| unnamed) {
                    Some(section) => c_str_hash2(name_hash_keys, headers.shstrtab, section.sh_name),
                    None => c_str_hash2(name_hash_keys, symbols.strtab, symbol.st_name),
                }
            });
        if let Some(row) = sig_out.get_mut(n) {
            *row = GsymMeta { len: sig.len() as u32, flags: 0, h: hash, c: confirm };
        }
        let shard = (hash as usize & (NAME_SHARDS - 1)) as u8;
        out[n] = ComdatGroup {
            confirm,
            members: bytemuck::cast_slice(members),
            sig_len: sig.len() as u32,
            shard,
            comdat: flags & GRP_COMDAT != 0,
        };
        shard_counts[usize::from(shard)] += 1;
        n += 1;
    }
    let mut offsets = [0u32; NAME_SHARDS + 1];
    for sh in 0..NAME_SHARDS {
        offsets[sh + 1] = offsets[sh] + shard_counts[sh];
    }
    let groups = &out[..n];
    let order = storage.with_arena(|arena| arena.slice_zeroed::<ComdatGroupId>(groups.len()));
    let mut cursor = offsets;
    for (gi, g) in groups.iter().enumerate() {
        let sh = g.shard_index();
        order[cursor[sh] as usize] = ComdatGroupId::from_usize_unchecked(gi);
        cursor[sh] += 1;
    }
    Ok(ComdatTables {
        groups,
        order: &*order,
        offsets: storage.with_arena(|arena| &*arena.boxed(offsets)),
        signatures: &sig_out[..n.min(sig_out.len())],
    })
}
/// The tables that a relink cache keeps besides the file.
struct Recorded<'a> {
    globals: &'a [GsymMeta],
    signatures: &'a [GsymMeta],
    name_lengths: &'a [SectionNameLength],
}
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
fn section_sizes<'link>(
    storage: &'link LinkStorage,
    sections: &[Shdr],
) -> bald_input_facts::section_sizes::SectionSizes<'link> {
    bald_input_facts::section_sizes::SectionSizes::record(sections, storage.slice(sections.len(), 0u16))
}
/// Parse an object, or return `None` at the LTO probe.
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
    let cached = options.cache.is_enabled().then_some((headers, scan.names.lengths()));
    let gsym_meta =
        global_symbol_metadata(par, storage, name_hash_keys, symbols, lookup, cached, options.prehashed_globals);
    let version_codes = version_codes(storage, symbols, gsym_meta);
    let comdats = parse_comdat_tables(
        storage,
        name_hash_keys,
        name,
        headers,
        &scan,
        symbols,
        gsym_meta,
        lookup,
        options.cache_key.is_some(),
    )?;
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
    Ok(object_file(par, storage, name, data, options)?.map(|object| storage.boxed_no_drop(object)))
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
