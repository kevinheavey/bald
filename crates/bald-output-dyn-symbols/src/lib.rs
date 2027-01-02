use bald_error::implementation::{integer_context as int_context, integer_context_message as int_context_message};
use bald_parallel_write::image::ImageMut;
use std::ops::{IndexMut, Range};

use anyhow::{Context, Result, bail};
use bald_elf_abi::{Sym, Sym32};
use bald_elf_types::{Arch, SHF_ALLOC, SHF_TLS, STB_GLOBAL};
use bald_error::InternalErrorExt as _;
use bald_input_cache_state as cache;
use bald_input_cache_types::SymbolSlot;
use bald_input_types::{DynamicSymbolId, FileRef, InputSymbolId};
use bald_layout_ifunc_aliases::origins::Origins;
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_types::{CopyAlias, DynInfo, Layout};
use bald_output_dyn_entry::{Records, alias_symbol, marker_sections, section_at, validate_name_offset};
use bald_par::Par;
use bald_resolve_types::Resolution;
use rayon::prelude::*;
use rustc_hash::FxHashMap;

#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub fn write_symbols<'link>(
    par: &Par,
    cache_session: cache::CacheRecorder<'_>,
    out: &mut ImageMut<'_>,
    files: &[FileRef<'link>],
    resolution: &Resolution<'link>,
    layout: &Layout<'link>,
    info: &DynInfo,
    interp_path: &str,
) -> Result<Vec<Sym>> {
    let dynamic = &info.metadata;
    let arch = layout.target.arch;
    let outsecs = &layout.sections.outsecs;
    let shared = layout.dynamic.shared;
    let pic = shared || layout.image.pie;
    let iplt = &layout.synthetic.iplt;
    let script_metadata = bald_script_rejected::metadata::redefined(files, resolution, dynamic.lld);
    let output_ranges = validate_output_ranges(out.len(), layout, info, interp_path.len())?;

    // Output section index (in the section header table) per outsec;
    // SHN_XINDEX past the reserved range, with no table to say more.
    let sec_indices = bald_layout_segments::header_indices(outsecs, &layout.sections.order);
    let sec_shndx: Vec<u16> =
        sec_indices.into_iter().map(|index| bald_layout_placement::symbol_section(index).0).collect();
    let common_shndx = layout.sections.common_sec.map(|sec| sec_shndx[sec.index()]).unwrap_or(0);
    let mut by_addr: Vec<(u64, u64, u16)> = (layout.sections.order.iter())
        .map(|&section| (&outsecs[section], sec_shndx[section.index()]))
        .filter(|(o, _)| o.flags & SHF_ALLOC != 0 && o.flags & SHF_TLS == 0)
        .map(|(o, shndx)| (o.addr, o.addr + o.size, shndx))
        .collect();
    let image_end = layout
        .sections
        .order
        .iter()
        .rev()
        .map(|id| &outsecs[*id])
        .find(|s| s.flags & SHF_ALLOC != 0 && s.flags & SHF_TLS == 0 && s.size != 0)
        .map_or(0, |s| s.addr + s.size);
    by_addr.sort_unstable();
    // COPY relocations are keyed by global, while dynsyms use GNU-hash order.
    // Avoid rescanning all copies for each imported symbol. Reverse insertion
    // retains the first copy's address if a caller supplies a repeated global.
    let copy_addresses: FxHashMap<_, _> = dynamic
        .copies
        .iter()
        .rev()
        .map(|copy| (copy.global, (copy.address, section_at(&by_addr, copy.address).unwrap_or(0), copy.weak)))
        .collect();
    // Incremental recording: every dynsym entry defined by a regular object
    // symbol gets an (input sym -> dynsym entry) slot.
    let recording = cache::incremental_enabled(cache_session.read());
    let mut dynsym_slots: Vec<Vec<SymbolSlot<DynamicSymbolId>>> =
        if recording { vec![Vec::new(); files.len()] } else { Vec::new() };
    // Copy aliases sit among the hashed exports, at the indices layout
    // gave them, in ascending order.
    let aliases = &dynamic.copy_aliases;
    let ordinary = 1 + dynamic.dynsyms.len() + aliases.len();
    let total = output_ranges.symbol_count;
    if aliases.windows(2).any(|pair| pair[0].index.index() >= pair[1].index.index())
        || aliases.first().is_some_and(|alias| alias.index.index() == 0)
        || aliases.last().is_some_and(|alias| alias.index.index() >= total)
    {
        return Err(bald_error::internal("internal error: dynamic-symbol alias index is out of order"));
    }
    let ifunc_origins = (dynamic.lld
        && pic
        && !iplt.slots.is_empty()
        && (!resolution.defsym_aliases.is_empty() || !resolution.script_symbols.is_empty()))
    .then(|| Origins::new(resolution, true));
    let marker_sections = marker_sections(resolution, outsecs);
    let records = Records {
        files,
        resolution,
        layout,
        dynamic,
        script_metadata: script_metadata.as_deref(),
        sec_shndx: &sec_shndx,
        common_shndx,
        by_addr: &by_addr,
        image_end,
        copy_addresses: &copy_addresses,
        ifunc_origins: ifunc_origins.as_ref(),
        marker_sections: &marker_sections,
    };
    // .dynsym: null entry, then imports. Canonical-PLT functions are UNDEF
    // with st_value = their PLT entry; COPY symbols are defined at the copy.
    let mut dynsyms: Vec<Sym> = vec![bytemuck::Zeroable::zeroed(); total];
    let mut runs: Vec<Result<Vec<(InputSymbolId, DynamicSymbolId)>>> = Vec::new();
    runs.resize_with((ordinary - 1).div_ceil(RUN), || Ok(Vec::new()));
    let maker = RecordRows { records: &records, recording };
    fill_runs(par, &mut dynsyms[1..ordinary], aliases, &maker, &mut runs);
    let runs = runs.into_iter().collect::<Result<Vec<_>>>()?;
    for &(index, symbol) in &dynamic.sparc_registers {
        dynsyms[index.index()] = symbol;
    }
    if let Some((index, name)) = dynamic.unaligned_base {
        // A hidden defined symbol with value zero supplies the load bias to
        // bytewise absolute relocations without exporting a user-visible name.
        validate_name_offset(name, dynamic.dynstr.len())?;
        dynsyms[index.index()] = Sym {
            st_name: name.get(),
            st_info: STB_GLOBAL << 4,
            st_other: 2,
            st_shndx: by_addr.first().map_or(1, |entry| entry.2),
            st_value: 0,
            st_size: 0,
        };
    }
    if !dynamic.lld
        && layout.sections.order.len() >= usize::from(bald_elf_types::SHN_LORESERVE)
        && dynsyms.iter().any(|symbol| symbol.st_shndx == bald_elf_types::SHN_XINDEX)
    {
        bail!("GNU dynamic-symbol section index needs an unsupported extended-index table");
    }
    for (defined, index) in runs.into_iter().flatten() {
        dynsym_slots
            .get_mut(defined.file.index())
            .internal_context("internal error: dynamic-symbol cache slot references missing input file")?
            .push(SymbolSlot::new(defined.sym, index));
    }
    write_symbol_payloads(
        out,
        arch,
        output_ranges.interp.map(|range| (range, interp_path)),
        (output_ranges.dynstr, &dynamic.dynstr),
        (output_ranges.dynsym.clone(), &dynsyms),
        par,
    )?;
    if recording && !output_ranges.dynsym.is_empty() {
        cache::record_dynsym_base(cache_session, output_ranges.dynsym_offset);
        for (i, slots) in dynsym_slots.into_iter().enumerate() {
            if !slots.is_empty() {
                cache::record_dynsym_slots(cache_session, files[i].cache_record, slots);
            }
        }
    }
    Ok(dynsyms)
}

/// Fill runs of the table in parallel. The hashed exports are ordered by .gnu.hash bucket, so consecutive entries reach
/// unrelated globals and input symbols: one thread walking half a million of them was a chain of cache misses longer than
/// the rest of the dynamic-section writers.
const RUN: usize = 4096;

/// Makes the rows of the symbol table.
trait MakeRows<S> {
    fn of_alias(&self, alias: &CopyAlias) -> Result<Sym>;

    /// The ordinary symbol at this position, for the row `index`.
    fn ordinary(&self, position: usize, index: usize, slots: &mut Vec<S>) -> Result<Sym>;
}

struct RecordRows<'a, 'link> {
    records: &'a Records<'a, 'link>,
    /// Incremental recording: every entry that a regular object defines gets a slot.
    recording: bool,
}

// Successive .gnu.hash buckets rarely name adjacent definitions. Fetch
// each link in the chain a few rows before the next one will need it.
// Only ordinary section indexes are useful hints. The actual lookup in
// Records::at still handles extended indexes and all diagnostics.
#[inline(always)]
fn prefetch_row(records: &Records<'_, '_>, position: usize) {
    use bald_parallel_write::prefetch_read;
    const STEP: usize = 4;
    let ids = &records.dynamic.dynsyms;
    let globals = &records.resolution.globals;
    if let Some(&id) = ids.get(position + 3 * STEP) {
        if let Some(global) = globals.get(id.index()) {
            prefetch_read(&global.def);
        }
        if let Some(value) = records.resolution.values.as_slice().get(id.index()) {
            prefetch_read(value);
        }
    }
    let definition = |at: usize| {
        let id = ids.get(at)?;
        let bald_resolve_types::Definition::Section(def) = globals.get(id.index())?.def else {
            return None;
        };
        let file = def.file.index();
        Some((file, records.files.get(file)?.symbols.get(def.sym.index())?))
    };
    if let Some((_, sym)) = definition(position + 2 * STEP) {
        prefetch_read(sym);
    }
    if let Some((file, sym)) = definition(position + STEP)
        && let Some(placements) = records.layout.sections.placements.get(file)
        && let Some(placement) = placements.slot(usize::from(sym.st_shndx))
    {
        prefetch_read(placement);
    }
}

impl MakeRows<(InputSymbolId, DynamicSymbolId)> for RecordRows<'_, '_> {
    #[inline(always)]
    fn of_alias(&self, alias: &CopyAlias) -> Result<Sym> {
        alias_symbol(alias, self.records.dynamic, self.records.copy_addresses)
    }

    #[inline(always)]
    fn ordinary(
        &self,
        position: usize,
        index: usize,
        slots: &mut Vec<(InputSymbolId, DynamicSymbolId)>,
    ) -> Result<Sym> {
        if self.records.dynamic.dynsyms.len() >= RUN {
            prefetch_row(self.records, position);
        }
        let sym = self.records.at(position)?;
        if self.recording
            && let Some(defined) = self.records.owner(self.records.dynamic.dynsyms[position])
        {
            slots.push((defined, DynamicSymbolId::from_usize_unchecked(index)));
        }
        Ok(sym)
    }
}

/// Fill the rows from 1 on. Each run has a place in `runs` for its slots or its error.
#[inline(always)]
fn fill_runs<S: Send>(
    par: &Par,
    rows: &mut [Sym],
    aliases: &[CopyAlias],
    maker: &(impl MakeRows<S> + Sync),
    runs: &mut [Result<Vec<S>>],
) {
    par.chunks_mut(rows, RUN)
        .zip(par.iter_mut(runs))
        .enumerate()
        .for_each(|(run, (rows, slots))| *slots = fill_run(rows, 1 + run * RUN, aliases, maker));
}

/// Fill one run and return the slots of its symbols.
#[inline(always)]
fn fill_run<S>(rows: &mut [Sym], start: usize, aliases: &[CopyAlias], maker: &impl MakeRows<S>) -> Result<Vec<S>> {
    let mut slots = Vec::new();
    fill_rows(rows, start, aliases, maker, &mut slots)?;
    Ok(slots)
}

/// Fill consecutive rows of the symbol table, the first with index `start`. The aliases ascend by index and take
/// their own rows. The other rows are the ordinary symbols in order, which `maker` makes from their position and row.
#[inline(always)]
#[expect(clippy::needless_range_loop, reason = "the Lean proof reads the loop by index")]
fn fill_rows<S>(
    rows: &mut [Sym],
    start: usize,
    aliases: &[CopyAlias],
    maker: &impl MakeRows<S>,
    slots: &mut Vec<S>,
) -> Result<()> {
    let mut alias = aliases.partition_point(|alias| alias.index.index() < start);
    let mut global = start - 1 - alias;
    for position in 0..rows.len() {
        let index = start + position;
        rows[position] = if alias < aliases.len() && aliases[alias].index.index() == index {
            alias += 1;
            maker.of_alias(&aliases[alias - 1])?
        } else {
            global += 1;
            maker.ordinary(global - 1, index, slots)?
        };
    }
    Ok(())
}

/// How a table gets into the file. The slices have the same length.
pub trait CopyTable {
    fn copy(&self, destination: &mut [u8], source: &[u8]);
}

impl CopyTable for Par {
    fn copy(&self, destination: &mut [u8], source: &[u8]) {
        par_copy(self, destination, source);
    }
}

/// Copies on the calling thread.
pub struct Sequential;

impl CopyTable for Sequential {
    fn copy(&self, destination: &mut [u8], source: &[u8]) {
        destination.copy_from_slice(source);
    }
}

/// Serialize the validated payload ranges. An empty table range denotes a
/// section without file contents. Finish ELF32 narrowing before writing
/// anything so a range error leaves the output untouched. `out` is an [`ImageMut`].
pub fn write_symbol_payloads(
    out: &mut impl IndexMut<Range<usize>, Output = [u8]>,
    arch: Arch,
    interp: Option<(Range<usize>, &str)>,
    (string_range, strings): (Range<usize>, &[u8]),
    (symbol_range, symbols): (Range<usize>, &[Sym]),
    copy: &impl CopyTable,
) -> Result<()> {
    if arch.is_32bit() {
        let narrowed = narrow(symbols)?;
        copy_payloads(out, interp, (string_range, strings), (symbol_range, bytemuck::cast_slice(&narrowed)), copy)
    } else {
        copy_payloads(out, interp, (string_range, strings), (symbol_range, bytemuck::cast_slice(symbols)), copy)
    }
}

fn narrow(symbols: &[Sym]) -> Result<Vec<Sym32>> {
    let mut narrowed = Vec::with_capacity(symbols.len());
    for symbol in symbols {
        narrowed.push(Sym32::try_from(symbol)?);
    }
    Ok(narrowed)
}

/// Write each payload that has a range in the file.
fn copy_payloads(
    out: &mut impl IndexMut<Range<usize>, Output = [u8]>,
    interp: Option<(Range<usize>, &str)>,
    (string_range, strings): (Range<usize>, &[u8]),
    (symbol_range, symbols): (Range<usize>, &[u8]),
    copy: &impl CopyTable,
) -> Result<()> {
    if !symbol_range.is_empty() && symbols.len() != symbol_range.end - symbol_range.start {
        return Err(bald_error::internal("internal error: dynamic-symbol table size changed during emission"));
    }
    // A script can make `.interp` NOBITS: LLD then writes no path.
    if let Some((range, interp_path)) = interp
        && !range.is_empty()
    {
        out[range].copy_from_slice(interp_path.as_bytes());
    }
    if !string_range.is_empty() {
        copy.copy(&mut out[string_range], strings);
    }
    if !symbol_range.is_empty() {
        copy.copy(&mut out[symbol_range], symbols);
    }
    Ok(())
}

/// Copy a multi-MiB table (half a million exports' names) on every thread.
fn par_copy(par: &Par, destination: &mut [u8], source: &[u8]) {
    const CHUNK: usize = 1 << 20;
    assert_eq!(destination.len(), source.len());
    (par.chunks_mut(destination, CHUNK)).zip(par.chunks(source, CHUNK)).for_each(|(to, from)| to.copy_from_slice(from));
}

struct SymbolOutputRanges {
    symbol_count: usize,
    interp: Option<Range<usize>>,
    dynstr: Range<usize>,
    dynsym: Range<usize>,
    dynsym_offset: u64,
}

fn validate_output_ranges(
    output_len: usize,
    layout: &Layout<'_>,
    info: &DynInfo,
    interp_len: usize,
) -> Result<SymbolOutputRanges> {
    let dynamic = &info.metadata;
    let outsecs = &layout.sections.outsecs;
    if dynamic.dynsyms.len() != dynamic.dynsym_name_offs.len() {
        return Err(bald_error::internal("internal error: dynamic symbols and name offsets differ in length"));
    }
    let symbol_count = dynamic.checked_dynsym_len().context("dynamic-symbol count overflows")?;
    if symbol_count > u32::MAX as usize {
        bail!("too many dynamic symbols");
    }
    let symbol_size =
        if layout.target.arch.is_32bit() { std::mem::size_of::<Sym32>() } else { std::mem::size_of::<Sym>() };
    let dynsym_len = symbol_count.checked_mul(symbol_size).context("dynamic-symbol table size overflows")?;
    let interp = info
        .layout
        .interp_sec
        .map(|section| {
            let required = interp_len.checked_add(1).context("dynamic interpreter path is too long")?;
            validate_payload_range(output_len, outsecs, section, required, ".interp")?;
            validate_payload_range(output_len, outsecs, section, interp_len, ".interp")
        })
        .transpose()?;
    let dynsym_section = outsecs
        .get(info.layout.dynsym_sec.index())
        .internal_context("internal error: missing .dynsym output section")?;
    Ok(SymbolOutputRanges {
        symbol_count,
        interp,
        dynstr: validate_payload_range(output_len, outsecs, info.layout.dynstr_sec, dynamic.dynstr.len(), ".dynstr")?,
        dynsym: validate_payload_range(output_len, outsecs, info.layout.dynsym_sec, dynsym_len, ".dynsym")?,
        dynsym_offset: dynsym_section.offset.get(),
    })
}

fn validate_payload_range(
    output_len: usize,
    outsecs: &[OutputSection],
    section: OutputSectionId,
    payload_len: usize,
    name: &str,
) -> Result<Range<usize>> {
    let output_section = outsecs
        .get(section.index())
        .with_internal_context(|| format!("internal error: missing {name} output section"))?;
    if output_section.is_nobits() {
        return Ok(0..0);
    }
    let payload_len_u64 = u64::try_from(payload_len).map_err(|e| int_context(e, "output payload is too large"))?;
    if payload_len_u64 > output_section.size {
        return Err(bald_error::internal(format!("internal error: {name} payload exceeds its output section")));
    }
    let start = usize::try_from(output_section.offset).map_err(|conversion_error| {
        int_context_message(conversion_error, format!("{name} offset exceeds address space"))
    })?;
    let end = start.checked_add(payload_len).with_context(|| format!("{name} output range overflows"))?;
    if end > output_len {
        return Err(bald_error::internal(format!("internal error: {name} extends past the output image")));
    }
    Ok(start..end)
}

/// This arm owns generated bytes; ordinary input-only .interp contents stay intact.
pub fn write_static_interpreter(out: &mut ImageMut<'_>, section: &OutputSection, path: &str) -> Result<()> {
    let required =
        path.len().checked_add(1).ok_or_else(|| bald_error::implementation::missing("interpreter path is too long"))?;
    if required as u64 > section.size {
        return Err(bald_error::implementation::missing("interpreter path exceeds its output section"));
    }
    let start = usize::try_from(section.offset.get()).map_err(|error| {
        bald_error::implementation::integer_context(error, "interpreter output offset exceeds usize")
    })?;
    let end = start
        .checked_add(required)
        .ok_or_else(|| bald_error::implementation::missing("interpreter output range overflows"))?;
    let bytes = out
        .get_mut(start..end)
        .ok_or_else(|| bald_error::implementation::missing("interpreter payload exceeds output"))?;
    bytes[..path.len()].copy_from_slice(path.as_bytes());
    bytes[path.len()] = 0;
    Ok(())
}
