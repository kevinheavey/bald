mod record;
use anyhow::{Context, Result, bail, ensure};
use bald_coff::CoffObject;
use bald_coff_types::{
    IMAGE_REL_AMD64_ADDR32, IMAGE_REL_AMD64_ADDR32NB, IMAGE_REL_AMD64_ADDR64, IMAGE_REL_AMD64_REL32,
    IMAGE_REL_AMD64_REL32_5, IMAGE_REL_ARM64_ADDR32, IMAGE_REL_ARM64_ADDR64, IMAGE_REL_ARM64_REL32,
    IMAGE_SCN_MEM_DISCARDABLE, IMAGE_SYM_ABSOLUTE, IMAGE_SYM_CLASS_EXTERNAL, Reloc,
};
use bald_pe_image_layout::symbols::{ImportAddresses, Symbols};
use bald_pe_write_plan::PeOptions;
use bald_pe_write_prepare::Prepared;
use bald_pe_write_types::OutputSectionId;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use std::cmp::Reverse;
use std::collections::BinaryHeap;
struct Entry<'a> {
    input: (usize, usize, usize),
    import: &'a [u8],
    offset: u64,
    bits: u32,
}
pub struct Table<'a> {
    entries: Vec<Entry<'a>>,
    runtime_relocator_known: bool,
    relocator_reference: Option<(OutputSectionId, u64)>,
    loader: Option<Box<bald_pe_auto_import_loader::Reserved<'a>>>,
    record: Option<Box<record::Recorder<'a>>>,
}
/// How often [`follow_aliases`] passes over all aliases before it looks up
/// those that wait for a name.
const PASSES: usize = 4;

/// Give each alias of a name in `imported` that name's import, as passes over
/// `aliases` until one adds nothing would.
fn follow_aliases<'n>(
    imported: &mut FxHashMap<&'n [u8], &[u8]>,
    aliases: impl Iterator<Item = (&'n [u8], &'n [u8])> + Clone,
) {
    if imported.is_empty() {
        return;
    }
    for _ in 0..PASSES {
        let before = imported.len();
        for (from, to) in aliases.clone() {
            if !imported.contains_key(from)
                && let Some(&target) = imported.get(to)
            {
                imported.insert(from, target);
            }
        }
        if imported.len() == before {
            return;
        }
    }
    // What the passes would add next, by pass and place in it.
    let aliases: Vec<_> = aliases.filter(|(from, _)| !imported.contains_key(from)).collect();
    let mut waiting = FxHashMap::<&[u8], Vec<usize>>::default();
    let mut next = BinaryHeap::new();
    for (at, (_, to)) in aliases.iter().enumerate() {
        waiting.entry(to).or_default().push(at);
        if imported.contains_key(to) {
            next.push(Reverse((0, at)));
        }
    }
    while let Some(Reverse((pass, at))) = next.pop() {
        let (from, to) = aliases[at];
        if imported.contains_key(from) {
            continue;
        }
        imported.insert(from, imported[to]);
        for &alias in waiting.get(from).into_iter().flatten() {
            next.push(Reverse((pass + usize::from(alias <= at), alias)));
        }
    }
}
pub fn reserve<'a>(
    par: &bald_par::Par,
    objects: &[CoffObject<'_>],
    prepared: &mut Prepared<'_>,
    opts: &'a PeOptions,
    record_candidate: bool,
) -> Result<Table<'a>> {
    let mut pending = bald_pe_auto_import_loader::Plan::default();
    let mut table = Table {
        entries: Vec::new(),
        runtime_relocator_known: opts.runtime_relocator_known,
        relocator_reference: None,
        loader: None,
        record: (opts.auto_import && record_candidate).then(Default::default),
    };
    if (!opts.gnu_ld && opts.mingw_symbols()) || opts.gnu_default_layout() {
        let (out, offset) = bald_pe_write_prepare::reserve_rdata(prepared, 0)?;
        prepared.runtime_pseudo_reloc = Some((out, offset, 0));
    }
    if !opts.auto_import {
        return Ok(table);
    }
    let placements = &prepared.placements;
    // Definitions are only asked about auto-imported names and alias
    // sources: collect just those, not every external name of the link.
    let wanted: FxHashSet<&[u8]> = (opts.auto_import_symbols.iter().map(Vec::as_slice))
        .chain(prepared.symbols.weak_aliases.iter().chain(&prepared.symbols.directive_aliases).map(|&(from, _)| from))
        .collect();
    // Few names are wanted: rule out most others by length, not hash.
    let mut lengths = vec![false; wanted.iter().map(|name| name.len() + 1).max().unwrap_or(0)];
    for name in &wanted {
        lengths[name.len()] = true;
    }
    // With the link's name IDs, a symbol whose ID no wanted name has is
    // ruled out without reading its name.
    let ids_of = |names: &[&[u8]]| {
        prepared.names.map(|table| {
            let mut set = vec![false; table.count()];
            for id in names.iter().filter_map(|name| table.lookup(name)) {
                set[id] = true;
            }
            (table.table(), set)
        })
    };
    let wanted_ids = ids_of(&wanted.iter().copied().collect::<Vec<_>>());
    let wanted_ids = &wanted_ids;
    let defined: FxHashSet<_> = par
        .iter(objects)
        .enumerate()
        .flat_map_iter(|(oi, object)| {
            let ids = wanted_ids.as_ref().and_then(|(table, set)| Some((object.name_ids(*table)?, set)));
            object
                .symbols
                .iter()
                .enumerate()
                .filter(move |&(si, _)| {
                    ids.is_none_or(|(ids, set)| ids.get(si).is_none_or(|&id| id == u32::MAX || set[id as usize]))
                })
                .map(|(_, symbol)| symbol)
                .filter(move |symbol| {
                    symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL
                        && (symbol.section_number == IMAGE_SYM_ABSOLUTE
                            || (symbol.section_number == 0 && symbol.value != 0)
                            || (symbol.section_number > 0
                                && !placements[oi][symbol.section_number as usize - 1].dropped()))
                })
                .map(move |symbol| object.symbol_name(&symbol))
        })
        .filter(|name| lengths.get(name.len()).copied().unwrap_or(false) && wanted.contains(name))
        .collect();
    let mut imported: FxHashMap<&[u8], &[u8]> = opts
        .auto_import_symbols
        .iter()
        .filter(|name| !defined.contains(name.as_slice()))
        .map(|name| (name.as_slice(), name.as_slice()))
        .collect();
    let aliases = (prepared.symbols.weak_aliases.iter().chain(&prepared.symbols.directive_aliases))
        .filter(|(from, _)| !defined.contains(from))
        .map(|&(from, to)| (from, prepared.symbols.coff_weak_by_source.get(from).copied().unwrap_or(to)));
    follow_aliases(&mut imported, aliases);
    if let Some(recorder) = &mut table.record {
        recorder.aliases(&imported);
    }
    // Every relocation is read, in parallel; the few against an imported
    // name are then handled in input order, which keeps entries and the
    // first error as a serial pass gives them.
    let imported_ids = ids_of(&imported.keys().copied().collect::<Vec<_>>());
    let sites = |oi: usize, object: &CoffObject<'_>| -> Result<Vec<(usize, usize, Reloc)>> {
        let mut sites = Vec::new();
        // Whether each symbol names an imported definition: 0 not yet asked.
        let mut named = vec![0u8; object.symbols.len()];
        if let Some((ids, set)) = imported_ids.as_ref().and_then(|(table, set)| Some((object.name_ids(*table)?, set)))
            && ids.len() == named.len()
        {
            for ((named, &id), symbol) in named.iter_mut().zip(ids).zip(object.symbols.iter()) {
                if symbol.section_number == 0 && symbol.value == 0 {
                    let hit = if id == u32::MAX {
                        imported.contains_key(object.symbol_name(&symbol))
                    } else {
                        set[id as usize]
                    };
                    *named = 1 + u8::from(hit);
                }
            }
            // An object that references no imported name has no site. (A
            // relocation's out-of-range symbol is reported when it applies.)
            if !named.contains(&2) {
                return Ok(sites);
            }
        }
        for (si, section) in object.sections.iter().enumerate() {
            let placement = prepared.placements[oi][si];
            if placement.dropped()
                || placement.folded
                || section.characteristics & IMAGE_SCN_MEM_DISCARDABLE != 0
                || !prepared.outsecs[placement.out.index()].has_raw
            {
                continue;
            }
            for (ri, reloc) in object.relocs(si).enumerate() {
                let symbol = object
                    .symbols
                    .get(reloc.symbol.index())
                    .context("auto-import relocation symbol is out of range")?;
                if symbol.section_number != 0 || symbol.value != 0 {
                    continue;
                }
                let named = &mut named[reloc.symbol.index()];
                if *named == 0 {
                    *named = 1 + u8::from(imported.contains_key(object.symbol_name(&symbol)));
                }
                if *named == 2 {
                    sites.push((si, ri, reloc));
                }
            }
        }
        Ok(sites)
    };
    let sites: Vec<_> = if imported.is_empty() {
        Vec::new()
    } else {
        par.iter(objects).enumerate().map(|(oi, object)| sites(oi, object)).collect()
    };
    for (oi, sites) in sites.into_iter().enumerate() {
        let object = &objects[oi];
        let keys = std::cell::OnceCell::new();
        for (si, ri, reloc) in sites? {
            let section = &object.sections[si];
            let placement = prepared.placements[oi][si];
            {
                let symbol = &object.symbols.at(reloc.symbol.index());
                let import = imported[object.symbol_name(symbol)];
                let display = bstr::BStr::new(import);
                let i386 = matches!(
                    reloc.rtype,
                    bald_coff_types::IMAGE_REL_I386_DIR32 | bald_coff_types::IMAGE_REL_I386_REL32
                );
                // An ARM64EC image's x64 code relocates as x64.
                let arm64 = prepared.arm64
                    || prepared.arm64ec
                        && bald_coff_types::section_machine(object.header.machine, section.characteristics)
                            != bald_coff_types::IMAGE_FILE_MACHINE_AMD64;
                let bits = match (arm64, reloc.rtype) {
                    (_, 0) => continue,
                    _ if prepared.i386 && i386 => 32,
                    // GNU ld also takes image-relative fields. The runtime
                    // adds the variable's distance from the import slot
                    // whatever the field counts from.
                    (false, IMAGE_REL_AMD64_ADDR32NB) if opts.gnu_ld && !prepared.i386 => 32,
                    (_, bald_coff_types::IMAGE_REL_I386_DIR32NB) if opts.gnu_ld && prepared.i386 => 32,
                    _ if prepared.i386 => bail!(
                        "{}: auto-import of `{display}` uses unsupported i386 relocation type {:#x}",
                        object.name,
                        reloc.rtype
                    ),
                    (false, IMAGE_REL_AMD64_ADDR64) | (true, IMAGE_REL_ARM64_ADDR64) => 64,
                    (false, IMAGE_REL_AMD64_ADDR32 | IMAGE_REL_AMD64_REL32..=IMAGE_REL_AMD64_REL32_5)
                    | (true, IMAGE_REL_ARM64_ADDR32 | IMAGE_REL_ARM64_REL32) => 32,
                    _ => bail!(
                        "{}: auto-import of `{display}` uses unsupported runtime pseudo-relocation type {:#x}; use __declspec(dllimport) or a compiler-generated reference pointer",
                        object.name,
                        reloc.rtype
                    ),
                };
                if !opts.gnu_symbols && !prepared.i386 && bits < 64 {
                    prepared.warnings.push(format!("runtime pseudo relocation in {} against symbol {display} is too narrow (only {bits} bits wide); this can fail at runtime depending on memory layout", object.name).into());
                }
                ensure!(
                    (reloc.virtual_address as usize)
                        .checked_add(bits as usize / 8)
                        .is_some_and(|end| end <= object.section_data(section).len()),
                    "auto-import relocation field extends past its input section"
                );
                if opts.disable_runtime_pseudo_reloc {
                    let off = reloc.virtual_address as usize;
                    ensure!(
                        opts.gnu_symbols
                            && !prepared.arm64
                            && (prepared.i386 && reloc.rtype == bald_coff_types::IMAGE_REL_I386_DIR32
                                || !prepared.i386 && reloc.rtype == IMAGE_REL_AMD64_ADDR64)
                            && object.section_data(section)[off..off + if prepared.i386 { 4 } else { 8 }]
                                .iter()
                                .all(|&byte| byte == 0),
                        "auto-import of `{display}` requires runtime pseudo-relocations; remove --disable-runtime-pseudo-reloc"
                    );
                    pending.push(import, placement.out, placement.off + off as u64);
                    continue;
                }
                if let Some(recorder) = &mut table.record {
                    let keys =
                        keys.get_or_init(|| bald_pe_incr_model::keys::section_keys(par, object, &prepared.comdats[oi]));
                    recorder.capture(record::Source {
                        owner: u32::try_from(oi)?,
                        source: bald_pe_incr_ordered_state::symbol_key(object.symbol_name(symbol)),
                        section: bald_pe_incr_ordered_state::symbol_key(&keys[si]),
                        offset: reloc.virtual_address,
                        bits: bald_pe_incr_pseudo_state::Width::new(bits).context("invalid pseudo-relocation width")?,
                        ordinal: u32::try_from(si)?,
                        import,
                    });
                }
                table.entries.push(Entry {
                    input: (oi, si, ri),
                    import,
                    offset: u64::from(reloc.virtual_address),
                    bits,
                });
            }
        }
    }
    if let Some(loader) = pending.reserve(prepared)? {
        table.loader = Some(Box::new(loader));
        return Ok(table);
    }
    if table.entries.is_empty() && !opts.gnu_ld && !opts.incremental {
        return Ok(table);
    }
    if opts.gnu_ld && !table.entries.is_empty() {
        table.relocator_reference =
            Some(bald_pe_write_prepare::reserve_rdata(prepared, if prepared.i386 { 4 } else { 8 })?);
    }
    let size = u64::try_from(table.entries.len())?
        .checked_add(1)
        .and_then(|count| count.checked_mul(12))
        .context("runtime pseudo-relocation table is too large")?;
    let (out, offset) = bald_pe_write_prepare::reserve_rdata(prepared, size)?;
    prepared.runtime_pseudo_reloc = Some((out, offset, size));
    Ok(table)
}
impl Table<'_> {
    /// Only the reserved runtime table can authorize a narrow address's wrap.
    /// Its input ordinals are sorted by the original object/section/relocation
    /// walk, even when a COFF relocation table is not sorted by address.
    pub fn apply_narrow_address(
        &self,
        file: &mut [u8],
        input: bald_pe_reloc_field::RelocInput,
        site: (usize, usize, usize),
        base_relocations: &mut Vec<(u64, u16)>,
    ) -> Result<bool> {
        if input.target_absolute
            || !matches!(
                (input.machine, input.rtype),
                (bald_coff_types::IMAGE_FILE_MACHINE_AMD64, IMAGE_REL_AMD64_ADDR32)
                    | (bald_coff_types::IMAGE_FILE_MACHINE_ARM64, IMAGE_REL_ARM64_ADDR32)
            )
            || self.entries.binary_search_by_key(&site, |entry| entry.input).is_err()
        {
            return Ok(false);
        }
        let address = (input.target_rva as u32).wrapping_add(input.image_base as u32);
        ensure!(
            bald_pe_fast_reloc::add_wrapping(file, input.field, address),
            "pseudo-relocation field extends past image"
        );
        base_relocations.push((input.site_rva, bald_pe_write_plan::IMAGE_REL_BASED_HIGHLOW));
        Ok(true)
    }
    pub fn writable_loader_sections(&self, prepared: &mut Prepared<'_>) {
        if let Some(loader) = &self.loader {
            loader.writable_sections(prepared);
        }
    }
    pub fn loader(&self) -> bool {
        self.loader.is_some()
    }
    pub fn import_directories(
        &self,
        file: &mut [u8],
        prepared: &Prepared<'_>,
        symbols: &Symbols<'_>,
        imports: &ImportAddresses,
        original: [u64; 4],
    ) -> Result<[u64; 4]> {
        self.loader.as_ref().map_or(Ok(original), |plan| plan.write(file, prepared, symbols, imports, original))
    }
    pub fn ownership(&self, symbols: &Symbols<'_>, gnu: bool) -> Option<u8> {
        self.record.as_ref().map(|_| record::ownership(symbols, gnu))
    }
    pub fn snapshot(self, prepared: &Prepared<'_>, owned: Option<u8>) -> Result<Option<Vec<u8>>> {
        match self.record {
            Some(recorder) => recorder
                .finish(&self.entries, prepared, owned.context("missing pseudo-relocation ownership")?)
                .map(Some),
            None => Ok(None),
        }
    }
    pub fn write(
        &self,
        file: &mut [u8],
        prepared: &Prepared<'_>,
        symbols: &Symbols<'_>,
        imports: &ImportAddresses,
    ) -> Result<()> {
        let Some((out, offset, size)) = prepared.runtime_pseudo_reloc.filter(|&(_, _, size)| size != 0) else {
            return Ok(());
        };
        let name: &[u8] = if prepared.i386 { b"__pei386_runtime_relocator" } else { b"_pei386_runtime_relocator" };
        ensure!(
            self.entries.is_empty() || self.runtime_relocator_known || symbols.definitions.contains_key(name),
            "auto-import requires the MinGW runtime function `{}`",
            bstr::BStr::new(name)
        );
        if let Some((reference, offset)) = self.relocator_reference {
            let relocator = symbols.definitions.get(name).context("missing runtime relocator definition")?;
            let at = usize::try_from(prepared.outsecs[reference.index()].file_off + offset)?;
            let width = if prepared.i386 { 4 } else { 8 };
            file.get_mut(at..at + width)
                .context("runtime relocator reference extends past image")?
                .copy_from_slice(&relocator.rva.to_le_bytes()[..width]);
        }
        let start = usize::try_from(prepared.outsecs[out.index()].file_off + offset)?;
        let end =
            start.checked_add(usize::try_from(size)?).context("runtime pseudo-relocation table range overflows")?;
        let bytes = file.get_mut(start..end).context("runtime pseudo-relocation table extends past image")?;
        bytes[..12].copy_from_slice(&[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]);
        for (entry, bytes) in self.entries.iter().zip(bytes[12..].as_chunks_mut::<12>().0) {
            let indirect = [b"__imp_".as_slice(), entry.import].concat();
            let iat = symbols
                .definitions
                .get(indirect.as_slice())
                .map(|d| d.rva)
                .or_else(|| imports.slots.get(entry.import).copied())
                .with_context(|| {
                    let name = bstr::BStr::new(entry.import);
                    format!("auto-import `{name}` has no IAT slot")
                })?;
            let placement = prepared.placements[entry.input.0][entry.input.1];
            let site = prepared.outsecs[placement.out.index()].rva + placement.off + entry.offset;
            for (dst, value) in
                bytes.as_chunks_mut::<4>().0.iter_mut().zip([u32::try_from(iat)?, u32::try_from(site)?, entry.bits])
            {
                *dst = value.to_le_bytes();
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::follow_aliases;
    use rustc_hash::FxHashMap;

    #[test]
    fn aliases_take_the_import_that_repeated_passes_give_them() {
        let mut state = 3u32;
        let mut random = |below: usize| {
            state = state.wrapping_mul(0x41c6_4e6d).wrapping_add(0x3039);
            (state >> 16) as usize % below
        };
        let names: Vec<_> = (0..200).map(|at| at.to_string().into_bytes()).collect();
        for _ in 0..3000 {
            let size = 2 + random(40);
            let used = &names[..size];
            let mut aliases: Vec<_> = (0..random(2 * size))
                .map(|_| {
                    let from = random(size);
                    // Mostly chains, so that many passes add a name.
                    let to = if random(4) == 0 { random(size) } else { (from + 1) % size };
                    (used[from].as_slice(), used[to].as_slice())
                })
                .collect();
            if random(2) == 0 {
                aliases.sort_unstable();
            }
            let mut imported: FxHashMap<&[u8], &[u8]> =
                (0..1 + random(3)).map(|_| used[random(size)].as_slice()).map(|name| (name, name)).collect();
            let mut plain = imported.clone();
            loop {
                let before = plain.len();
                for &(from, to) in &aliases {
                    if let Some(&target) = plain.get(to) {
                        plain.entry(from).or_insert(target);
                    }
                }
                if plain.len() == before {
                    break;
                }
            }
            follow_aliases(&mut imported, aliases.iter().copied());
            assert_eq!(imported, plain);
        }
    }

    #[test]
    fn a_long_chain_in_reverse_order_is_followed() {
        let names: Vec<_> = (0..200_000).map(|at| at.to_string().into_bytes()).collect();
        let mut imported = FxHashMap::from_iter([(names[0].as_slice(), b"dll".as_slice())]);
        follow_aliases(&mut imported, names.windows(2).rev().map(|pair| (pair[1].as_slice(), pair[0].as_slice())));
        assert_eq!(imported.len(), names.len());
        assert!(imported.values().all(|&import| import == b"dll"));
    }
}
