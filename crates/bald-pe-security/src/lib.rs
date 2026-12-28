use anyhow::{Context, Result, ensure};
use bald_coff::CoffObject;
use bald_coff_types::{IMAGE_REL_I386_REL32, IMAGE_SCN_MEM_EXECUTE, SymbolId};
use bald_pe_guard_counts::Target;
use bald_pe_image_layout::symbols::{ImportAddresses, Symbols};
use bald_pe_incr_synthetic::{
    COUNT_NAMES, ENCLAVE_NAME, FLAGS_NAME, FLAGS_OWNED, Guard, Policies, TABLE_NAMES, mangle,
};
use bald_pe_warning::{GuardField, LoadConfig, Warning};
use bald_pe_write_plan::{Def, NO_RVA, PeOptions};
use bald_pe_write_prepare::Prepared;
use bald_pe_write_types::OutputSectionId;
use rayon::prelude::*;
use rustc_hash::FxHashMap;

struct Table {
    entries: Vec<Target>,
    out: Option<OutputSectionId>,
    offset: u64,
    values: Vec<u32>,
    owners: Vec<(u32, u32)>,
    counts: Vec<(u32, u32)>,
}
pub struct Security {
    tables: [Table; 5],
    flags: u64,
    /// x86: set IMAGE_DLLCHARACTERISTICS_NO_SEH (see `no_seh`).
    safe_seh: bool,
    cf_owners: Vec<u32>,
    recording: bool,
    force_no_seh: bool,
    pending: Vec<(Vec<u8>, u32)>,
    origins: [Option<(u32, u32, u32)>; 5],
}
const SAFE_SEH: usize = Policies::SAFESEH;

pub fn reserve(
    par: &bald_par::Par,
    objects: &[CoffObject<'_>],
    prepared: &mut Prepared<'_>,
    opts: &PeOptions,
    ec_thunks: Option<usize>,
) -> Result<Security> {
    let mut tables: [Table; 5] = std::array::from_fn(|_| Table {
        entries: Vec::new(),
        out: None,
        offset: 0,
        values: Vec::new(),
        owners: Vec::new(),
        counts: Vec::new(),
    });
    let scanned: Vec<Result<_>> = par
        .iter(objects)
        .enumerate()
        .map(|(oi, object)| {
            let mut entries: [Vec<Target>; 5] = std::array::from_fn(|_| Vec::new());
            let mut warnings: Vec<Warning> = Vec::new();
            let features = object
                .symbol_index()
                .features
                .iter()
                .map(|&index| object.symbols.at(index as usize))
                .filter(|s| object.symbol_name(s) == b"@feat.00")
                .fold(0, |features, s| features | s.value);
            let (cf, ehcont) = (features & 0x800 != 0, features & 0x4000 != 0);
            let mut read_indices = |kind: usize, name: &[u8], data: &[u8], entries: &mut [Vec<Target>; 5]| {
                if !data.len().is_multiple_of(4) {
                    warnings.push(
                        format!(
                            "{}: ignoring invalid symbol table index section {}",
                            object.name,
                            String::from_utf8_lossy(name)
                        )
                        .into(),
                    );
                    return;
                }
                for bytes in data.as_chunks::<4>().0 {
                    let index = u32::from_le_bytes(*bytes);
                    let Some(symbol) = object.symbols.get(index as usize) else {
                        warnings.push(
                            format!(
                                "{}: ignoring invalid symbol table index {index} in section {}",
                                object.name,
                                String::from_utf8_lossy(name)
                            )
                            .into(),
                        );
                        continue;
                    };
                    if symbol.storage_class == 0 {
                        continue;
                    }
                    entries[kind].push(Target::Input(oi, SymbolId::from_u32(index), true));
                    if kind == 1 {
                        let name = object.symbol_name(&symbol);
                        let name = name.strip_prefix(b"__imp_").unwrap_or(name);
                        if let Some(&offset) = prepared.delay_plan.load_thunks.get(name) {
                            entries[0].push(Target::Delay(oi, offset));
                        }
                    }
                }
            };
            if opts.safe_seh {
                ensure!(features & 1 != 0, "/safeseh: {} is not compatible with SEH", object.name);
                for si in object.guard_sections().filter(|&si| object.section_name_at(si) == b".sxdata") {
                    read_indices(SAFE_SEH, b".sxdata", object.section_data(&object.sections[si]), &mut entries);
                }
            }
            if !opts.guard_cf {
                return Ok((cf, entries, warnings));
            }
            for si in object.guard_sections() {
                let name = object.section_name_at(si);
                let kind = match name {
                    b".gfids$y" if cf => 0,
                    b".giats$y" if cf => 1,
                    b".gljmp$y" if cf && opts.guard_longjmp => 2,
                    b".gehcont$y" if ehcont && opts.guard_ehcont => 3,
                    _ => continue,
                };
                let owner = bald_pe_comdat::association_owner(&prepared.comdats[oi], si)
                    .context("cyclic CFG COMDAT association")?;
                if owner == si || !prepared.placements[oi][owner].dropped() {
                    read_indices(kind, name, object.section_data(&object.sections[si]), &mut entries);
                }
            }
            if !cf {
                // What patches record has every reference; otherwise one to
                // each symbol is enough.
                let every = opts.incremental && opts.incremental_record;
                let mut seen = vec![false; object.symbols.len()];
                for (si, _) in prepared.placements[oi].kept().filter(|(_, placement)| !placement.folded) {
                    for reloc in object.relocs(si) {
                        // As lld-link: an x86 REL32 is a direct call or
                        // jump, not an address taken (on AMD64 it also
                        // forms addresses, so it counts there).
                        if prepared.i386 && reloc.rtype == IMAGE_REL_I386_REL32 {
                            continue;
                        }
                        let seen = seen.get_mut(reloc.symbol.index()).with_context(|| {
                            format!("{}: COFF relocation symbol is outside the symbol table", object.name)
                        })?;
                        if every || !std::mem::replace(seen, true) {
                            entries[0].push(Target::Input(oi, reloc.symbol, false));
                        }
                    }
                }
            }
            Ok((cf, entries, warnings))
        })
        .collect();
    let mut instrumented = false;
    let mut cf_owners = Vec::new();
    let mut scanned: Vec<_> = scanned.into_iter().collect::<Result<_>>()?;
    for (oi, (cf, _, warnings)) in scanned.iter_mut().enumerate() {
        let cf = *cf;
        prepared.warnings.append(warnings);
        instrumented |= cf;
        if cf && opts.incremental && opts.incremental_record {
            cf_owners.push(oi as u32);
        }
    }
    for (kind, table) in tables.iter_mut().enumerate() {
        let group = par.iter_mut(&mut scanned).map(|(_, entries, _)| std::mem::take(&mut entries[kind])).collect();
        table.entries = bald_parallel_write::par_flatten(par, group);
    }
    // ARM64EC: the x64 export thunks are address-taken too, as lld-link
    // lists them, with their targets; `resolve` adds them, within the bound
    // the caller gives.
    let thunks = ec_thunks.filter(|_| opts.guard_cf).unwrap_or_default();
    if opts.guard_cf {
        tables[0].entries.push(Target::Named(opts.image.entry.as_bytes().to_vec()));
        for export in &prepared.export_requests {
            if !export.is_forwarder() {
                tables[0].entries.push(Target::Named(export.target_name().as_slice().to_vec()));
            }
        }
    }
    if thunks != 0 || tables.iter().any(|table| !table.entries.is_empty()) {
        // Distinct provisional ranges tell targets apart before the layout.
        let mut address = 0x10000u64;
        for section in &mut prepared.outsecs {
            section.rva = address;
            address = address
                .checked_add(section.size.max(1))
                .and_then(|v| v.checked_add(0x1000))
                .context("CFG provisional address overflow")?;
        }
        let imports = bald_pe_image_layout::symbols::provisional_import_addresses(prepared);
        let full = || -> Result<Vec<usize>> {
            let symbols = bald_pe_image_layout::symbols::resolve(par, objects, opts, prepared)?;
            let weak =
                prepared.symbols.local_weak.iter().enumerate().map(|(index, alias)| (alias.name, index)).collect();
            let no_thunks = FxHashMap::default();
            let lookup = (&symbols, &weak, &no_thunks);
            Ok((tables.iter().enumerate())
                .map(|(kind, table)| {
                    let mut values: Vec<_> = (table.entries.iter())
                        .filter_map(|entry| target_rva(entry, kind, objects, prepared, lookup, &imports))
                        .collect();
                    values.sort_unstable();
                    values.dedup();
                    values.len()
                })
                .collect())
        };
        let entries = tables.each_ref().map(|table| &table.entries[..]);
        let direct = bald_pe_guard_counts::direct(par, objects, prepared, entries, &imports);
        let counts = match direct {
            // Debug builds, as the tests run, prove the counts as the full resolver does.
            Some(counts) if cfg!(debug_assertions) => {
                assert_eq!(counts, full()?, "direct CFG counts differ from the full resolver");
                counts
            }
            Some(counts) => counts,
            None => full()?,
        };
        for section in &mut prepared.outsecs {
            section.rva = 0;
        }
        let mut counts = counts;
        counts[0] += thunks;
        for (table, count) in tables.iter_mut().zip(counts) {
            if count == 0 {
                continue;
            }
            let size = u64::try_from(count)?.checked_mul(4).context("CFG table size overflows u64")?;
            let (index, offset) = bald_pe_write_prepare::reserve_rdata(prepared, size)?;
            table.out = Some(index);
            table.offset = offset;
        }
    }
    Ok(Security {
        safe_seh: opts.safe_seh,
        cf_owners,
        recording: opts.incremental && opts.incremental_record,
        force_no_seh: opts.no_seh || opts.image.dll_characteristics & 0x400 != 0,
        pending: Vec::new(),
        origins: [None; 5],
        tables,
        flags: if opts.guard_cf {
            0x500 | if opts.guard_longjmp { 0x10000 } else { 0 } | if opts.guard_ehcont { 0x400000 } else { 0 }
        } else if instrumented {
            0x100
        } else {
            0
        },
    })
}

impl Security {
    pub fn resolve(
        &mut self,
        par: &bald_par::Par,
        objects: &[CoffObject<'_>],
        prepared: &Prepared<'_>,
        symbols: &mut Symbols<'_>,
        imports: &ImportAddresses,
        thunks: &[GuardThunk],
    ) -> Result<()> {
        if self.recording {
            for (i, &name) in TABLE_NAMES.iter().enumerate() {
                self.origins[i] = symbols.definitions.get(mangle(name, prepared.i386)).and_then(|def| {
                    def.source_object().map(|owner| (owner as u32, def.rva as u32, def.out.index() as u32))
                });
            }
        }
        // Index local weak fallbacks once; many exported weak functions must
        // not turn CFG resolution into a scan of every alias per target.
        let local_weak: FxHashMap<_, _> = if self.tables.iter().any(|table| !table.entries.is_empty()) {
            prepared.symbols.local_weak.iter().enumerate().map(|(index, alias)| (alias.name, index)).collect()
        } else {
            FxHashMap::default()
        };
        let by_thunk: FxHashMap<u64, Option<u64>> = thunks.iter().map(|thunk| (thunk.rva, thunk.target)).collect();
        for (kind, table) in self.tables.iter_mut().enumerate() {
            // The generator already reserved this maximum table extent.
            // Reuse the same bound for transient rows, without repeated copies.
            if self.recording {
                table.values.reserve(table.entries.len());
                table.owners.reserve(table.entries.len());
            }
            // Every entry's target in parallel, recorded in order.
            let shared: &Symbols<'_> = symbols;
            let lookup = (shared, &local_weak, &by_thunk);
            let resolved: Vec<Option<u64>> = par
                .iter(&table.entries)
                .map(|entry| target_rva(entry, kind, objects, prepared, lookup, imports))
                .collect();
            if !self.recording {
                let values = par.iter(&resolved).filter_map(|&rva| rva).map(|rva| Ok(u32::try_from(rva)?));
                table.values = values.collect::<Result<_>>()?;
            }
            for (entry, resolved) in table.entries.iter().zip(resolved).filter(|_| self.recording) {
                if let Some(rva) = resolved {
                    let rva = u32::try_from(rva)?;
                    table.values.push(rva);
                    if self.recording {
                        let owner = match entry {
                            Target::Input(oi, _, _) | Target::Delay(oi, _) => *oi as u32,
                            Target::Named(_) => u32::MAX,
                        };
                        table.owners.push((owner, rva));
                    }
                } else if self.recording
                    && let Target::Input(oi, id, true) = entry
                    && objects[*oi].symbols.at(id.index()).section_number == 0
                {
                    self.pending
                        .push((objects[*oi].symbol_name(&objects[*oi].symbols.at(id.index())).to_vec(), *oi as u32));
                }
            }
            if kind == 0 {
                // lld-link's `maybeAddAddressTakenFunction`: a thunk the
                // entry point, an export or an address taken names, and the
                // function it enters (a hybrid patchable one's `$hp_target`).
                let listed = thunks.iter().filter(|thunk| thunk.listed).map(|thunk| thunk.rva);
                let taken: Vec<u64> = (table.values.iter().map(|&rva| u64::from(rva)))
                    .filter(|rva| by_thunk.contains_key(rva))
                    .chain(listed)
                    .collect();
                let targets = taken.iter().filter_map(|rva| by_thunk.get(rva).copied().flatten());
                let added: Vec<u64> = taken.iter().copied().chain(targets).collect();
                for rva in added {
                    let rva = u32::try_from(rva)?;
                    table.values.push(rva);
                    if self.recording {
                        table.owners.push((u32::MAX, rva));
                    }
                }
            }
            par.sort_unstable(&mut table.values);
            if self.recording {
                table.counts.reserve(table.values.len());
                for &rva in &table.values {
                    match table.counts.last_mut() {
                        Some((last, count)) if *last == rva => *count += 1,
                        _ => table.counts.push((rva, 1)),
                    }
                }
            }
            table.values.dedup();
            symbols.absolutes.insert(mangle(COUNT_NAMES[kind], prepared.i386), table.values.len() as u64);
            if table.values.is_empty() {
                symbols.absolutes.insert(mangle(TABLE_NAMES[kind], prepared.i386), 0);
            } else {
                let out = table.out.context("CFG table has no output section")?;
                symbols.replace_definition(
                    mangle(TABLE_NAMES[kind], prepared.i386),
                    Def::synthetic(prepared.outsecs[out.index()].rva + table.offset, out),
                );
            }
        }
        // Without a SafeSEH table an i386 load configuration's references
        // read as no table, as lld-link defines them; other machines have
        // no such symbols.
        if !self.safe_seh {
            if prepared.i386 {
                symbols.absolutes.insert(TABLE_NAMES[SAFE_SEH], 0);
                symbols.absolutes.insert(COUNT_NAMES[SAFE_SEH], 0);
            } else {
                symbols.absolutes.remove(mangle(TABLE_NAMES[SAFE_SEH], false));
                symbols.absolutes.remove(mangle(COUNT_NAMES[SAFE_SEH], false));
            }
        }
        symbols.absolutes.entry(mangle(ENCLAVE_NAME, prepared.i386)).or_insert(0);
        symbols.absolutes.insert(mangle(FLAGS_NAME, prepared.i386), self.flags);
        Ok(())
    }
    pub fn pending(&self) -> &[(Vec<u8>, u32)] {
        &self.pending
    }
    /// The generator's own tables, even when a user config names a custom table.
    pub fn snapshot(
        &self,
        prepared: &Prepared<'_>,
        symbols: &Symbols<'_>,
        imports: &ImportAddresses,
    ) -> Option<Guard<'static>> {
        let cf = self.flags & 0x400 != 0;
        let mut facts = Guard {
            active: Policies::new(cf.then_some((self.flags & 0x10000 != 0, self.flags & 0x400000 != 0)), self.safe_seh),
            flags: self.flags as u32,
            cf_owners: self.cf_owners.clone(),
            origins: self.origins,
            ..Guard::default()
        };
        if facts.active.is_empty() && facts.cf_owners.is_empty() {
            return None;
        }
        if self.force_no_seh {
            facts.active.force_no_seh();
        }
        for (i, table) in self.tables.iter().enumerate() {
            let rva = table.out.map_or(0, |out| prepared.outsecs[out.index()].rva + table.offset);
            facts.tables[i].rva = u32::try_from(rva).expect("checked full PE table RVA");
            facts.tables[i].count = u32::try_from(table.values.len()).expect("checked full PE table count");
            facts.tables[i].capacity = u32::try_from(table.values.len()).expect("checked full PE table capacity");
            let binding = if table.values.is_empty() { 0 } else { rva };
            let name = mangle(TABLE_NAMES[i], prepared.i386);
            let owned = symbols.definitions.get(name).map_or_else(
                || symbols.absolutes.get(name) == Some(&0),
                |def| def.source().is_none() && def.rva == binding,
            );
            if owned {
                facts.owned |= 1 << i;
            }
            let name = mangle(COUNT_NAMES[i], prepared.i386);
            if !symbols.definitions.contains_key(name)
                && symbols.absolutes.get(name) == Some(&(table.values.len() as u64))
            {
                facts.owned |= 1 << (i + 5);
            }
        }
        let name = mangle(FLAGS_NAME, prepared.i386);
        if !symbols.definitions.contains_key(name) && symbols.absolutes.get(name) == Some(&self.flags) {
            facts.owned |= FLAGS_OWNED;
        }
        let width = if prepared.i386 { 4 } else { 8 };
        facts.slots = imports
            .slots
            .values()
            .map(|&rva| {
                let start = u32::try_from(rva).expect("checked import slot RVA");
                (start, start.checked_add(width).expect("checked import slot extent"))
            })
            .collect();
        facts.merge_slots();
        if cf && let Some(layout) = prepared.delay_layout {
            for (name, &offset) in &prepared.delay_plan.load_thunks {
                if let Some(&iat) = imports.slots.get(name) {
                    facts.delay.push((
                        u32::try_from(iat).expect("checked IAT RVA"),
                        u32::try_from(prepared.outsecs[layout.text.index()].rva + layout.text_off + offset)
                            .expect("checked delay thunk RVA"),
                    ));
                }
            }
            facts.delay.sort_unstable();
        }
        if facts.active.any_table() {
            facts.proof = bald_pe_guard_proof::Proof::record(
                std::array::from_fn(|i| self.tables[i].owners.as_slice()),
                std::array::from_fn(|i| self.tables[i].counts.as_slice()),
            );
        }
        Some(facts)
    }

    pub fn write(&self, file: &mut [u8], prepared: &Prepared<'_>) -> Result<()> {
        for table in &self.tables {
            let Some(out) = table.out else {
                continue;
            };
            let offset = usize::try_from(prepared.outsecs[out.index()].file_off + table.offset)?;
            let bytes =
                file.get_mut(offset..offset + table.values.len() * 4).context("CFG table extends past image")?;
            for (dst, rva) in bytes.as_chunks_mut::<4>().0.iter_mut().zip(&table.values) {
                *dst = rva.to_le_bytes();
            }
        }
        Ok(())
    }
}
/// The resolved symbols, local weak fallbacks by name, and ARM64EC export
/// thunks' targets by thunk RVA.
type Lookup<'l, 's> = (&'l Symbols<'s>, &'l FxHashMap<&'l [u8], usize>, &'l FxHashMap<u64, Option<u64>>);

/// An ARM64EC export thunk `/guard:cf` may list: its RVA, the RVA of the
/// function it enters, for a thunk the link makes, and whether the entry
/// point or an export lists it whatever else takes its address.
pub struct GuardThunk {
    pub rva: u64,
    pub target: Option<u64>,
    pub listed: bool,
}

fn target_rva(
    entry: &Target,
    kind: usize,
    objects: &[CoffObject<'_>],
    prepared: &Prepared<'_>,
    lookup: Lookup<'_, '_>,
    imports: &ImportAddresses,
) -> Option<u64> {
    let symbols = lookup.0;
    match entry {
        Target::Input(oi, id, explicit) => {
            let symbol = &objects[*oi].symbols.at(id.index());
            let locals = symbols.local_rvas.object(*oi, &objects[*oi], &prepared.placements[*oi])?;
            if let Some(rva) = locals.get(id.index()).filter(|&rva| rva != NO_RVA) {
                let placement = prepared.placements[*oi][symbol.section_number as usize - 1];
                let executable = prepared.outsecs[placement.out.index()].chars & IMAGE_SCN_MEM_EXECUTE != 0;
                (*explicit || kind != 0 || (executable && symbol.sym_type & 0x30 == 0x20)).then_some(rva)
            } else {
                let typed = kind == 0 && !*explicit;
                let name = || objects[*oi].symbol_name(symbol);
                // Most are defined, and found without reading their names.
                let ids = symbols.definitions.id_table().and_then(|table| objects[*oi].name_ids(table));
                let known = ids.and_then(|ids| ids.get(id.index())).copied().filter(|&id| id != u32::MAX);
                let rva = match known.and_then(|id| symbols.definitions.get_at(Some(id as usize), name)) {
                    Some(&def) => defined(def, kind, typed, objects, prepared, lookup.2)?,
                    None => named(name(), kind, typed, objects, prepared, lookup, imports)?,
                };
                Some(imports.seen_by(&objects[*oi], name, rva))
            }
        }
        Target::Named(name) => named(name, kind, kind == 0, objects, prepared, lookup, imports),
        Target::Delay(_, offset) => {
            prepared.delay_layout.map(|layout| prepared.outsecs[layout.text.index()].rva + layout.text_off + offset)
        }
    }
}

/// The address of `def` in a table of this `kind`, if that lists it.
fn defined(
    def: Def,
    kind: usize,
    typed: bool,
    objects: &[CoffObject<'_>],
    prepared: &Prepared<'_>,
    thunks: &FxHashMap<u64, Option<u64>>,
) -> Option<u64> {
    let function = || {
        def.source().is_some_and(|(object, symbol)| {
            (objects.get(object))
                .is_some_and(|object| (object.symbols.get(symbol)).is_some_and(|symbol| symbol.sym_type & 0x30 == 0x20))
        })
    };
    let executable = prepared.outsecs[def.out.index()].chars & IMAGE_SCN_MEM_EXECUTE != 0;
    (kind != 0 || executable && (!typed || function() || thunks.contains_key(&def.rva))).then_some(def.rva)
}

/// The address a by-name CFG target resolves to. A `typed` one, an address
/// an uninstrumented object takes or the entry or an export, is a function
/// only as lld-link's `maybeAddAddressTakenFunction` sees one: an input's
/// definition of COFF function type in an executable section, or an import
/// thunk; never a linker-made definition.
fn named(
    name: &[u8],
    kind: usize,
    typed: bool,
    objects: &[CoffObject<'_>],
    prepared: &Prepared<'_>,
    (symbols, local_weak, thunks): Lookup<'_, '_>,
    imports: &ImportAddresses,
) -> Option<u64> {
    // CFG is resolved before the general alias publication pass, because its
    // table/count symbols must themselves be available to aliases. Follow only
    // missing names here, preserving the direct-definition fast path.
    let mut name = name;
    for _ in 0..=prepared.symbols.alias_limit() {
        let definition = symbols.definitions.get(name).copied().or_else(|| {
            if symbols.absolutes.contains_key(name) {
                return None;
            }
            let alias = &prepared.symbols.local_weak[*local_weak.get(name)?];
            let symbol = &objects[alias.object].symbols.at(alias.target.index());
            if symbol.section_number <= 0 || symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL {
                return None;
            }
            let (oi, rvas) = (alias.object, &symbols.local_rvas);
            let rva = rvas.object(oi, &objects[oi], &prepared.placements[oi])?.get(alias.target.index())?;
            let placement = prepared.placements[alias.object][symbol.section_number as usize - 1];
            (rva != NO_RVA).then(|| Def::from_input(rva, placement.out, alias.object, alias.target.index()))
        });
        if let Some(def) = definition {
            return defined(def, kind, typed, objects, prepared, thunks);
        }
        if symbols.absolutes.contains_key(name) {
            return None;
        }
        if let Some(&fallback) = prepared.symbols.coff_weak_by_source.get(name) {
            name = fallback;
            continue;
        }
        let imported = if kind == 1 {
            name.strip_prefix(b"__imp_").and_then(|name| imports.slots.get(name)).copied()
        } else {
            imports.thunks.get(name).copied()
        };
        if imported.is_some() {
            return imported;
        }
        let &fallback = prepared.symbols.alternate_by_source.get(name)?;
        name = fallback;
    }
    None
}

impl Security {
    /// lld-link's IMAGE_DLLCHARACTERISTICS_NO_SEH under `/safeseh`: no
    /// handler, or no load configuration to point the loader at them.
    pub fn no_seh(&self, has_load_config: bool) -> bool {
        self.safe_seh && (self.tables[SAFE_SEH].values.is_empty() || !has_load_config)
    }
}

/// Loader configuration requires the ABI name's actual definition. A weak
/// external fallback resolves ordinary relocations but does not define this root.
pub fn config_definition<'a>(objects: &[CoffObject<'_>], i386: bool, symbols: &'a Symbols<'_>) -> Option<&'a Def> {
    let name: &[u8] = if i386 { b"__load_config_used" } else { b"_load_config_used" };
    let def = symbols.definitions.get(name)?;
    if let Some((object, symbol)) = def.source() {
        let object = objects.get(object)?;
        if object.symbol_name(&object.symbols.get(symbol)?) != name {
            return None;
        }
    }
    Some(def)
}

pub fn load_config(
    file: &[u8],
    objects: &[CoffObject<'_>],
    prepared: &Prepared<'_>,
    symbols: &Symbols<'_>,
) -> Result<[u64; 2]> {
    let Some(def) = config_definition(objects, prepared.i386, symbols) else {
        return Ok([0, 0]);
    };
    let section = &prepared.outsecs[def.out.index()];
    ensure!(section.has_raw, "_load_config_used points to uninitialized data");
    ensure!(section.size.saturating_sub(def.rva - section.rva) >= 4, "_load_config_used section chunk is too small");
    let chunk_bytes = def.source().and_then(|(object, symbol)| {
        let object = objects.get(object)?;
        let symbol = object.symbols.get(symbol)?;
        let section = object.sections.get(usize::try_from(symbol.section_number - 1).ok()?)?;
        Some(if section.pointer_to_raw_data == 0 {
            0
        } else {
            u64::from(section.size_of_raw_data).saturating_sub(symbol.value.into())
        })
    });
    ensure!(
        chunk_bytes.is_none_or(|bytes| bytes >= 4),
        "_load_config_used section chunk is too small or uninitialized"
    );
    let offset = usize::try_from(section.file_off + def.rva - section.rva)?;
    let size =
        u32::from_le_bytes(file.get(offset..offset + 4).context("truncated load configuration")?.try_into().unwrap());
    ensure!(u64::from(size) <= section.size - (def.rva - section.rva), "load configuration extends past its section");
    // As lld-link: the structure must also fit the input section holding it,
    // or the loader would read whatever the layout put after it.
    if let Some(bytes) = chunk_bytes {
        ensure!(
            u64::from(size) <= bytes,
            "_load_config_used specifies a size larger than its containing section chunk"
        );
    }
    Ok([def.rva, u64::from(size)])
}

/// lld-link's checkLoadConfig: the structure's alignment, then each CFG
/// field `/guard:cf` needs, in order, until one the structure is too small
/// to contain; a field differing from the linker's table or count is not
/// set correctly.
pub fn config_warning(
    file: &[u8],
    (objects, symbols): (&[CoffObject<'_>], &Symbols<'_>),
    opts: &PeOptions,
    prepared: &Prepared<'_>,
    config: Option<&Def>,
) -> Vec<Warning> {
    let Some(def) = config.filter(|_| !opts.gnu_ld) else { return Vec::new() };
    let mut warnings = Vec::new();
    let expected = if prepared.i386 { 4 } else { 8 };
    let chunk_align = def.source().and_then(|(object, symbol)| {
        let object = objects.get(object)?;
        let section = usize::try_from(object.symbols.get(symbol)?.section_number).ok()?.checked_sub(1)?;
        Some(bald_coff_types::align_of_characteristics(object.sections.get(section)?.characteristics))
    });
    if let Some(align) = chunk_align.filter(|&align| align < expected) {
        warnings.push(
            format!(
                "'_load_config_used' is misaligned (expected alignment to be {expected} bytes, got {align} instead)"
            )
            .into(),
        );
    } else if def.rva % expected != 0 {
        warnings.push(
            format!("'_load_config_used' is misaligned (RVA is 0x{:X} not aligned to {expected} bytes)", def.rva)
                .into(),
        );
    }
    if !opts.guard_cf {
        return warnings;
    }
    let section = &prepared.outsecs[def.out.index()];
    let Some(at) = usize::try_from(section.file_off + def.rva - section.rva).ok() else { return warnings };
    let read = |offset: usize, width: usize| -> Option<u64> {
        let bytes = file.get(at.checked_add(offset)?..at.checked_add(offset + width)?)?;
        Some(bytes.iter().rev().fold(0, |value, &byte| (value << 8) | u64::from(byte)))
    };
    let Some(size) = read(0, 4) else { return warnings };
    let (word, prefix) = if prepared.i386 { (4, "_") } else { (8, "") };
    let name = |base: &str| format!("{prefix}{base}");
    // A linker table is at its RVA from the image base; a count or flags word is absolute.
    let table = |offset, base: &str| {
        let rva = symbols.definitions.get(name(base).as_bytes()).filter(|def| def.source().is_none())?.rva;
        Some(read(offset, word)? != opts.image.base + rva)
    };
    let absolute = |offset, width, base: &str| {
        let value = *symbols.absolutes.get(name(base).as_bytes())?;
        Some(read(offset, width)? != value)
    };
    // (field, its offset and width, the linker symbol, table or absolute),
    // grouped by the guard level that needs them.
    let (flags_end, iat_end, longjmp_end, ehcont_end) =
        if prepared.i386 { (0x5c, 0x70, 0x78, 0xac) } else { (0x94, 0xb0, 0xc0, 0x118) };
    let offsets: [usize; 9] = if prepared.i386 {
        [0x50, 0x54, 0x58, 0x68, 0x6c, 0x70, 0x74, 0xa4, 0xa8]
    } else {
        [0x80, 0x88, 0x90, 0xa0, 0xa8, 0xb0, 0xb8, 0x108, 0x110]
    };
    type Check<'s> = (&'s str, usize, usize, &'s str, bool);
    let groups: [(bool, GuardField, u64, Vec<Check<'_>>); 3] = [
        (
            true,
            GuardField::Flags,
            flags_end,
            vec![
                ("GuardCFFunctionTable", offsets[0], word, "__guard_fids_table", true),
                ("GuardCFFunctionCount", offsets[1], word, "__guard_fids_count", false),
                ("GuardFlags", offsets[2], 4, "__guard_flags", false),
            ]
            .into_iter()
            .chain(
                (size >= iat_end)
                    .then_some([
                        ("GuardAddressTakenIatEntryTable", offsets[3], word, "__guard_iat_table", true),
                        ("GuardAddressTakenIatEntryCount", offsets[4], word, "__guard_iat_count", false),
                    ])
                    .into_iter()
                    .flatten(),
            )
            .collect(),
        ),
        (
            opts.guard_longjmp,
            GuardField::LongJumpTargetCount,
            longjmp_end,
            vec![
                ("GuardLongJumpTargetTable", offsets[5], word, "__guard_longjmp_table", true),
                ("GuardLongJumpTargetCount", offsets[6], word, "__guard_longjmp_count", false),
            ],
        ),
        (
            opts.guard_longjmp && opts.guard_ehcont,
            GuardField::EhContinuationCount,
            ehcont_end,
            vec![
                ("GuardEHContinuationTable", offsets[7], word, "__guard_eh_cont_table", true),
                ("GuardEHContinuationCount", offsets[8], word, "__guard_eh_cont_count", false),
            ],
        ),
    ];
    for (enabled, needed, end, checks) in groups {
        if !enabled {
            break;
        }
        if size < end {
            warnings.push(LoadConfig::NoGuardField(needed).into());
            break;
        }
        for (field, offset, width, symbol, is_table) in checks {
            let wrong = if is_table { table(offset, symbol) } else { absolute(offset, width, symbol) };
            if wrong == Some(true) {
                warnings.push(format!("{field} not set correctly in '_load_config_used'").into());
            }
        }
    }
    warnings
}
