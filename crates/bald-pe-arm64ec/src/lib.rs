//! What an ARM64EC image adds to a plain one, as lld-link 23 writes it: the
//! hybrid code map, the redirection metadata section, the `__chpe_metadata`
//! symbols the CRT's load configuration names, and a `.pdata` split into its
//! ARM64 records (the extra RFE table) and its x64 ones (the exception
//! directory). Placement already ordered the code (`bald_pe_arm64ec_order`).
use anyhow::{Context, Result, ensure};
use bald_coff::CoffObject;
use bald_coff_types::IMAGE_FILE_MACHINE_AMD64;
use bald_pe_arm64ec_order::{Range, chunk_machine, is_code_section};
use bald_pe_image_layout::symbols::Symbols;
use bald_pe_write_plan::{Def, OutSec};
use bald_pe_write_prepare::Prepared;
use bald_pe_write_types::{InputSectionRef, OutputSectionId};
mod export;

const REDIRECTION_SECTION: &[u8] = b".a64xrm";
/// One `chpe_range_entry`: the range's start RVA with its type in the low
/// bits, and its length.
const CODE_MAP_ENTRY: u64 = 8;
/// One `chpe_code_range_entry`: an x64 range's start and end, and its entry.
const CODE_RANGE_ENTRY: u64 = 12;
/// One `chpe_redirection_entry`, an export thunk's and its function's RVAs;
/// a zero one ends the table.
const REDIRECTION_ENTRY: u64 = 8;

/// Symbols lld-link defines as linker-made addresses with no chunk (RVA 0).
const NULL_ADDRESSES: [&[u8]; 6] = [
    b"__arm64x_native_entrypoint",
    b"__guard_check_icall_a64n_fptr",
    b"__hybrid_auxiliary_iat",
    b"__hybrid_auxiliary_iat_copy",
    b"__hybrid_auxiliary_delayload_iat",
    b"__hybrid_auxiliary_delayload_iat_copy",
];

/// The tables an ARM64EC image reserves before layout.
pub struct Image {
    code_map: (OutputSectionId, u64),
    entries: usize,
    redirection: OutputSectionId,
    /// `.pdata`'s ARM64 and x64 records: (output, start, end) offsets.
    arm_pdata: Option<(OutputSectionId, u64, u64)>,
    x64_pdata: Option<(OutputSectionId, u64, u64)>,
    /// Each function with an entry thunk, and the thunk's section and offset.
    entry_thunks: Vec<(InputSectionRef, (InputSectionRef, u32))>,
    /// The export thunks, in `.hexpthk`'s order, and that section.
    export_thunks: Vec<export::Thunk>,
    hexpthk: Option<OutputSectionId>,
    imports: Option<bald_pe_arm64ec_import_layout::Imports>,
}

/// A non-empty contribution or a data output section, in image order:
/// (position of its output section in the image, offset in it, size, range).
type Item = (usize, u64, u64, Range);

/// An ARM64EC image's export thunks, found once placement is known.
pub struct ExportThunks(Vec<export::Thunk>);

impl ExportThunks {
    pub fn find(objects: &[CoffObject<'_>], prepared: &Prepared<'_>, entry: &[u8]) -> Self {
        Self(export::thunks(objects, prepared, entry))
    }

    /// The most `/guard:cf` entries the thunks add: each thunk the link
    /// makes, and the function it enters, and each of an object's own the
    /// entry point or an export lists.
    pub fn guarded(&self) -> usize {
        self.0.iter().map(|thunk| if thunk.custom.is_none() { 2 } else { usize::from(listed(thunk)) }).sum()
    }
}

/// An export thunk `/guard:cf` lists whatever else takes its address: the
/// entry point's or an export's.
fn listed(thunk: &export::Thunk) -> bool {
    thunk.entry || !thunk.exports.is_empty()
}

impl Image {
    /// The thunks `/guard:cf` may list (`ExportThunks::guarded`). An
    /// object's own lists only itself, a function of its own, as lld-link's.
    pub fn guard_thunks(&self, prepared: &Prepared<'_>) -> Vec<bald_pe_security::GuardThunk> {
        (self.export_thunks.iter().enumerate())
            .filter(|(_, thunk)| thunk.custom.is_none() || listed(thunk))
            .map(|(at, thunk)| bald_pe_security::GuardThunk {
                rva: self.thunk_rva(prepared, at),
                target: thunk.custom.is_none().then(|| {
                    let (section, value) = thunk.target;
                    let (out, offset) = position(prepared, section);
                    prepared.outsecs[out.index()].rva + offset + u64::from(value)
                }),
                listed: listed(thunk),
            })
            .collect()
    }

    /// Reserve the code map at the end of `.rdata` and add the redirection
    /// section, once placement and the output order are final.
    pub fn reserve(
        objects: &[CoffObject<'_>],
        prepared: &mut Prepared<'_>,
        export_thunks: ExportThunks,
        library: &[bald_coff_archive::ShortImport],
    ) -> Result<Self> {
        let entry_thunks = entry_thunks(objects, prepared)?;
        let padded = entry_thunks.iter().map(|&(function, _)| function).collect();
        let imports = bald_pe_arm64ec_import_layout::Imports::reserve(objects, prepared, library, &padded)?;
        let ExportThunks(export_thunks) = export_thunks;
        // The export table lists an exported function's export thunk.
        if let Some(plan) = &mut prepared.edata_plan {
            let exports = (export_thunks.iter().enumerate())
                .flat_map(|(at, thunk)| thunk.exports.iter().map(move |name| (name.as_slice(), at)));
            let thunks: rustc_hash::FxHashMap<&[u8], usize> = exports.collect();
            plan.rekey(|name| Some(Vec::from(export_key(*thunks.get(name)?)).into()));
        }
        let thunk_count = export_thunks.len() as u64;
        let generated = export_thunks.iter().filter(|thunk| thunk.custom.is_none()).count() as u64;
        let hexpthk = (generated != 0).then(|| {
            let id = OutputSectionId::from_usize_unchecked(prepared.outsecs.len());
            let size = generated * export::SIZE;
            prepared.outsecs.push(OutSec::unplaced(export::SECTION, export::CHARACTERISTICS, 4, size, true));
            // After `.text`, as lld-link orders its sections.
            // Or after the section a `/merge` put `.text` in.
            let text = prepared.out_index.get(b".text".as_slice());
            let text = prepared.order.iter().position(|out| Some(out) == text);
            prepared.order.insert(text.map_or(0, |at| at + 1), id);
            if !prepared.reserves.is_empty() {
                prepared.reserves.push((0, 0));
            }
            id
        });
        let redirection = OutputSectionId::from_usize_unchecked(prepared.outsecs.len());
        let size = (thunk_count + 1) * REDIRECTION_ENTRY;
        prepared.outsecs.push(OutSec::unplaced(REDIRECTION_SECTION, 0x4000_0040, 4, size, true));
        prepared.out_index.insert(REDIRECTION_SECTION, redirection);
        // lld-link's place for it: after the standard data sections, before
        // `.rsrc`, `.reloc` and the sections it does not know.
        let before = |out: &OutSec| {
            matches!(
                out.name.as_slice(),
                b".text"
                    | b".hexpthk"
                    | b".bss"
                    | b".rdata"
                    | b".cvinfo"
                    | b".buildid"
                    | b".data"
                    | b".pdata"
                    | b".idata"
                    | b".edata"
                    | b".didat"
            ) && out.chars & bald_coff_types::IMAGE_SCN_MEM_DISCARDABLE == 0
        };
        let at = prepared.order.iter().position(|out| !before(&prepared.outsecs[out.index()]));
        prepared.order.insert(at.unwrap_or(prepared.order.len()), redirection);
        if !prepared.reserves.is_empty() {
            prepared.reserves.push((0, 0));
        }
        // Counted with the redirection section, a data section, in the order, as the writer counts.
        // As the writer will count them, after the deferred merges (a
        // `/MERGE:.rdata=.text` brings data into the code it splits).
        let merges = Merges::pending(prepared);
        let entries = runs(&items(objects, prepared, &merges, hexpthk, imports.as_ref())).count();
        let size = u64::try_from(entries).context("ARM64EC code map size overflows")? * CODE_MAP_ENTRY
            + thunk_count * CODE_RANGE_ENTRY;
        // Unaligned, as lld-link's code map chunks are.
        let code_map = match prepared.out_index.get(b".rdata".as_slice()).copied() {
            Some(rdata) => {
                let section = &mut prepared.outsecs[rdata.index()];
                section.size += size;
                section.has_raw = true;
                section.initialized_size = None;
                (rdata, section.size - size)
            }
            None => bald_pe_write_prepare::reserve_rdata(prepared, size)?,
        };
        let (arm_pdata, x64_pdata) = pdata(objects, prepared);
        Ok(Self { code_map, entries, redirection, arm_pdata, x64_pdata, entry_thunks, export_thunks, hexpthk, imports })
    }

    /// The addresses of the imports' names, in an image that imports.
    pub fn import_addresses(&self, prepared: &Prepared<'_>) -> Option<bald_pe_image_layout::symbols::ImportAddresses> {
        Some(self.imports.as_ref()?.addresses(prepared))
    }

    /// The import address tables' directory entry, in an image that imports.
    pub fn iat_directory(&self, prepared: &Prepared<'_>) -> Option<[u64; 2]> {
        self.imports.as_ref()?.iat_directory(prepared)
    }

    /// Write the import tables and thunks, returning their base relocations.
    pub fn write_imports(
        &self,
        file: &mut [u8],
        prepared: &Prepared<'_>,
        symbols: &Symbols<'_>,
        image_base: u64,
    ) -> Result<Vec<(u64, u16)>> {
        self.imports.as_ref().map_or(Ok(Vec::new()), |imports| imports.write(file, prepared, symbols, image_base))
    }

    /// Export thunk `at`'s RVA: `.hexpthk` holds those the link makes, which
    /// come first, in order.
    fn thunk_rva(&self, prepared: &Prepared<'_>, at: usize) -> u64 {
        if let Some((section, _)) = self.export_thunks[at].custom {
            let (out, offset) = position(prepared, section);
            return prepared.outsecs[out.index()].rva + offset;
        }
        self.hexpthk.map_or(0, |out| prepared.outsecs[out.index()].rva) + at as u64 * export::SIZE
    }

    /// The RVAs of the export table's entries that are export thunks, by
    /// the key `reserve` gave them.
    pub fn export_rvas(&self, prepared: &Prepared<'_>) -> rustc_hash::FxHashMap<bstr::BString, u64> {
        (self.export_thunks.iter().enumerate())
            .filter(|(_, thunk)| !thunk.exports.is_empty())
            .map(|(at, _)| (export_key(at), self.thunk_rva(prepared, at)))
            .collect()
    }

    /// The entry point's export thunk's RVA, when the entry point is
    /// ARM64EC code: the loader calls it as x64 code.
    pub fn entry_rva(&self, prepared: &Prepared<'_>) -> Option<u64> {
        let at = self.export_thunks.iter().position(|thunk| thunk.entry)?;
        Some(self.thunk_rva(prepared, at))
    }

    fn code_map_rva(&self, prepared: &Prepared<'_>) -> u64 {
        prepared.outsecs[self.code_map.0.index()].rva + self.code_map.1
    }

    /// Define the CHPE metadata's symbols once layout assigned addresses.
    pub fn define<'a>(
        &self,
        objects: &'a [CoffObject<'a>],
        prepared: &Prepared<'a>,
        symbols: &mut Symbols<'a>,
    ) -> Result<()> {
        if let Some(out) = self.hexpthk {
            for (at, thunk) in self.export_thunks.iter().enumerate() {
                if let Some((object, symbol)) = thunk.name {
                    let name = objects[object].symbol_name(&objects[object].symbols.at(symbol));
                    symbols.replace_definition(name, Def::synthetic(self.thunk_rva(prepared, at), out));
                }
            }
        }
        if symbols.definitions.get(b"_load_config_used").is_none() {
            symbols.warnings.push("EC version of '_load_config_used' is missing".into());
        }
        let rdata = self.code_map.0;
        let code_map = self.code_map_rva(prepared);
        let section = |range: Option<(OutputSectionId, u64, u64)>| {
            range.map(|(out, start, end)| (prepared.outsecs[out.index()].rva + start, end - start, out))
        };
        let (rfe_rva, rfe_size, rfe_out) = section(self.arm_pdata).unwrap_or((0, 0, rdata));
        let synthetic = [
            (b"__hybrid_code_map".as_slice(), Def::synthetic(code_map, rdata)),
            // The export thunks' x64 code ranges follow the code map.
            (b"__x64_code_ranges_to_entry_points", Def::synthetic(code_map + self.entries as u64 * 8, rdata)),
            (
                b"__arm64x_redirection_metadata",
                Def::synthetic(prepared.outsecs[self.redirection.index()].rva, self.redirection),
            ),
            (b"__arm64x_extra_rfe_table", Def::synthetic(rfe_rva, rfe_out)),
        ];
        for (name, def) in synthetic.into_iter().chain(NULL_ADDRESSES.map(|name| (name, Def::synthetic(0, rdata)))) {
            symbols.absolutes.remove(name);
            symbols.replace_definition(name, def);
        }
        if let Some(imports) = &self.imports {
            imports.define(prepared, symbols);
        }
        for (name, value) in [
            (b"__hybrid_code_map_count".as_slice(), self.entries as u64),
            (b"__x64_code_ranges_to_entry_points_count", self.export_thunks.len() as u64),
            (b"__arm64x_redirection_metadata_count", self.export_thunks.len() as u64),
            (b"__arm64x_extra_rfe_table_size", rfe_size),
            (b"__hybrid_image_info_bitfield", 0),
        ] {
            symbols.absolutes.insert(name, value);
        }
        Ok(())
    }

    /// Write the code map and the redirection terminator, sort each half of
    /// `.pdata`, and return the exception directory: the x64 records.
    pub fn write(&self, file: &mut [u8], objects: &[CoffObject<'_>], prepared: &Prepared<'_>) -> Result<[u64; 2]> {
        let items = items(objects, prepared, &Merges::applied(prepared), self.hexpthk, self.imports.as_ref());
        let rva = |&(position, offset, ..): &Item| prepared.outsecs[prepared.order[position].index()].rva + offset;
        let mut table = Vec::with_capacity(self.entries * 8);
        for (first, last) in runs(&items) {
            let start = rva(first) & !0xfff;
            let end = rva(last) + last.2;
            let kind = first.3.code_map_type().context("ARM64EC code map run of data")?;
            let length = u32::try_from(end - start).context("ARM64EC code range exceeds 4 GiB")?;
            table.extend_from_slice(
                &(u32::try_from(start).context("ARM64EC code RVA exceeds 32 bits")? | kind).to_le_bytes(),
            );
            table.extend_from_slice(&length.to_le_bytes());
        }
        ensure!(table.len() == self.entries * 8, "ARM64EC code map changed size after layout");
        // Each export thunk: the link's own's code; then, by address, each
        // one's x64 code range (entered at its start) and its redirection to
        // its function.
        let mut entries = Vec::with_capacity(self.export_thunks.len());
        for (at, thunk) in self.export_thunks.iter().enumerate() {
            let rva = self.thunk_rva(prepared, at);
            let (out, offset) = position(prepared, thunk.target.0);
            let target = prepared.outsecs[out.index()].rva + offset + u64::from(thunk.target.1);
            let size = thunk.custom.map_or(export::SIZE, |(_, size)| size);
            entries.push((rva, size, target));
            if thunk.custom.is_some() {
                continue;
            }
            let section = &prepared.outsecs[self.hexpthk.context("ARM64EC export thunks lost their section")?.index()];
            let place = usize::try_from(section.file_off + at as u64 * export::SIZE)?;
            let code = export::code(rva, target);
            file.get_mut(place..place + code.len())
                .context("ARM64EC export thunk lies past the image")?
                .copy_from_slice(&code);
        }
        entries.sort_by_key(|&(rva, ..)| rva);
        let mut redirections = Vec::with_capacity((entries.len() + 1) * 8);
        for (rva, size, target) in entries {
            let word = |value: u64| u32::try_from(value).context("ARM64EC export thunk RVA exceeds 32 bits");
            let (rva, end, target) = (word(rva)?, word(rva + size)?, word(target)?);
            table.extend([rva, end, rva].iter().flat_map(|word| word.to_le_bytes()));
            redirections.extend([rva, target].iter().flat_map(|word| word.to_le_bytes()));
        }
        redirections.extend_from_slice(&[0; REDIRECTION_ENTRY as usize]);
        let at = usize::try_from(prepared.outsecs[self.code_map.0.index()].file_off + self.code_map.1)?;
        file.get_mut(at..at + table.len()).context("ARM64EC code map lies past the image")?.copy_from_slice(&table);
        let redirection = &prepared.outsecs[self.redirection.index()];
        let at = usize::try_from(redirection.file_off)?;
        file.get_mut(at..at + redirections.len())
            .context("ARM64EC redirection metadata lies past the image")?
            .copy_from_slice(&redirections);
        // Each entry thunk's offset from the last byte of the four ahead of
        // its function (the low bit set), as lld-link writes it.
        for &(function, (thunk, value)) in &self.entry_thunks {
            let (out, offset) = position(prepared, function);
            let section = &prepared.outsecs[out.index()];
            let (thunk_out, thunk_offset) = position(prepared, thunk);
            let target = prepared.outsecs[thunk_out.index()].rva + thunk_offset + u64::from(value);
            let delta = target.wrapping_sub(section.rva + offset).wrapping_add(1) as u32;
            let at = usize::try_from(section.file_off + offset - bald_pe_arm64ec_thunks::OFFSET_SIZE)?;
            let slot = file.get_mut(at..at + 4).context("ARM64EC entry thunk offset lies past the image")?;
            slot.copy_from_slice(&delta.to_le_bytes());
        }
        sort_records::<8>(file, objects, prepared, self.arm_pdata)?;
        sort_records::<12>(file, objects, prepared, self.x64_pdata)?;
        Ok(self.x64_pdata.map_or([0, 0], |(out, start, end)| [prepared.outsecs[out.index()].rva + start, end - start]))
    }
}

/// Sort one half of `.pdata` by function start, as lld-link sorts each.
fn sort_records<const N: usize>(
    file: &mut [u8],
    objects: &[CoffObject<'_>],
    prepared: &Prepared<'_>,
    range: Option<(OutputSectionId, u64, u64)>,
) -> Result<()> {
    let Some((out, start, end)) = range else { return Ok(()) };
    let size = end - start;
    if !size.is_multiple_of(N as u64) {
        let half = |object: &CoffObject<'_>, section: usize| {
            let machine = chunk_machine(object.header.machine, object.sections[section].characteristics);
            (machine == IMAGE_FILE_MACHINE_AMD64) == (N == 12)
        };
        return Err(bald_pe_image_layout::pdata::partial_records(objects, prepared, out, (size, N as u64), half));
    }
    let at = usize::try_from(prepared.outsecs[out.index()].file_off + start)?;
    let bytes = file.get_mut(at..at + size as usize).context(".pdata lies past the image")?;
    bytes.as_chunks_mut::<N>().0.sort_by_key(|record| u32::from_le_bytes(record[..4].try_into().unwrap()));
    Ok(())
}

/// Where each output section lands for the code map: its position in the
/// image order, or the section a merge moves it into, at an offset; and
/// whether it starts with a data marker (a data section with contents).
struct Merges {
    position: Vec<Option<usize>>,
    into: Vec<Option<(OutputSectionId, u64)>>,
    marked: Vec<bool>,
}

impl Merges {
    /// The layout once the deferred merges have moved their sections.
    fn applied(prepared: &Prepared<'_>) -> Self {
        let into = (0..prepared.outsecs.len())
            .map(|out| prepared.merged.get(out).copied().flatten().map(|merged| (merged.target, merged.offset)))
            .collect();
        Self { position: positions(prepared, &prepared.order), into, marked: marked(&prepared.outsecs) }
    }

    /// The layout the deferred merges will make: each source after all its
    /// destination holds, in rule order, and the rest in the order their
    /// characteristics then give them.
    fn pending(prepared: &Prepared<'_>) -> Self {
        let mut outsecs = prepared.outsecs.clone();
        let mut into = vec![None; outsecs.len()];
        for (rule, &(from, to)) in prepared.deferred_merges.iter().enumerate() {
            let named = |name: &[u8]| {
                prepared.out_index.get(name).copied().or_else(|| {
                    outsecs.iter().position(|out| out.name == name).map(OutputSectionId::from_usize_unchecked)
                })
            };
            let (Some(source), Some(target)) = (named(from), named(to)) else { continue };
            if source == target || into[source.index()].is_some() {
                continue;
            }
            into[source.index()] = Some((target, (rule as u64 + 1) << 40));
            let OutSec { chars, size, has_raw, .. } = outsecs[source.index()];
            let target = &mut outsecs[target.index()];
            target.size = target.size.max(size);
            target.has_raw |= has_raw;
            target.take_contents_of(chars);
        }
        let mut order = if prepared.deferred_merges.is_empty() {
            prepared.order.clone()
        } else {
            let text = prepared.out_index.get(b".text".as_slice()).copied();
            bald_pe_write_prepare::synthetics::output_order_with_text(&outsecs, text)
        };
        order.retain(|out| into[out.index()].is_none());
        Self { position: positions(prepared, &order), into, marked: marked(&outsecs) }
    }

    /// Output `out`'s position in the order, and where in that section it lies.
    fn locate(&self, mut out: OutputSectionId) -> Option<(usize, u64)> {
        let mut base = 0;
        for _ in 0..=self.into.len() {
            match self.into[out.index()] {
                Some((target, offset)) => (out, base) = (target, base + offset),
                None => return Some((self.position[out.index()]?, base)),
            }
        }
        None
    }
}

fn marked(outsecs: &[OutSec]) -> Vec<bool> {
    outsecs.iter().map(|out| out.size != 0 && !is_code_section(out.chars)).collect()
}

fn positions(prepared: &Prepared<'_>, order: &[OutputSectionId]) -> Vec<Option<usize>> {
    let mut position = vec![None; prepared.outsecs.len()];
    for (at, out) in order.iter().enumerate() {
        position[out.index()] = Some(at);
    }
    position
}

/// The image's non-empty contributions, and a data marker at the start of
/// each data section, in image order.
fn items(
    objects: &[CoffObject<'_>],
    prepared: &Prepared<'_>,
    merges: &Merges,
    hexpthk: Option<OutputSectionId>,
    imports: Option<&bald_pe_arm64ec_import_layout::Imports>,
) -> Vec<Item> {
    let mut items: Vec<Item> = (merges.position.iter().zip(&merges.marked))
        .filter_map(|(&at, &marked)| at.filter(|_| marked))
        .map(|at| (at, 0, 0, Range::Data))
        .collect();
    for (object, placements) in objects.iter().zip(&prepared.placements) {
        for (section, placement) in placements.iter().enumerate() {
            if placement.dropped() || placement.folded {
                continue;
            }
            let header = &object.sections[section];
            let size = u64::from(header.contribution_size());
            if let Some((at, base)) = merges.locate(placement.out).filter(|_| size != 0) {
                items.push((at, base + placement.off, size, Range::of_section(object, section)));
            }
        }
    }
    if let Some(out) = hexpthk
        && let Some((at, base)) = merges.locate(out)
    {
        items.push((at, base, prepared.outsecs[out.index()].size, Range::Amd64));
    }
    for (out, offset, size, range) in imports.into_iter().flat_map(bald_pe_arm64ec_import_layout::Imports::items) {
        if let Some((at, base)) = merges.locate(out) {
            items.push((at, base + offset, size, range));
        }
    }
    items.sort_unstable_by_key(|&(at, offset, size, range)| (at, offset, size != 0, range));
    // A range-extension thunk island is code of the range it follows.
    let mut islands: Vec<(usize, u64)> = (prepared.arm64_range_thunks.values())
        .filter_map(|thunk| merges.locate(thunk.out).map(|(at, base)| (at, base + thunk.off)))
        .collect();
    if islands.is_empty() {
        return items;
    }
    islands.sort_unstable();
    islands.dedup();
    let planned = items.len();
    for (at, offset) in islands {
        let before =
            items[..planned].partition_point(|&(item_at, item_offset, ..)| (item_at, item_offset) <= (at, offset));
        let range = before.checked_sub(1).map(|before| items[before]).filter(|item| item.0 == at).map(|item| item.3);
        items.push((at, offset, 12, range.filter(|&range| range != Range::Data).unwrap_or(Range::Arm64)));
    }
    items.sort_unstable_by_key(|&(at, offset, size, range)| (at, offset, size != 0, range));
    items
}

/// The code map's runs: the first and last item of each maximal sequence of
/// one code range.
fn runs(items: &[Item]) -> impl Iterator<Item = (&Item, &Item)> {
    let mut at = 0;
    std::iter::from_fn(move || {
        while items.get(at)?.3 == Range::Data {
            at += 1;
        }
        let first = &items[at];
        let mut last = first;
        while let Some(next) = items.get(at + 1).filter(|next| next.3 == first.3) {
            last = next;
            at += 1;
        }
        at += 1;
        Some((first, last))
    })
}

/// `.pdata`'s ARM64 and x64 records, as placement ordered them.
type Half = Option<(OutputSectionId, u64, u64)>;
fn pdata(objects: &[CoffObject<'_>], prepared: &Prepared<'_>) -> (Half, Half) {
    let Some(&out) = prepared.out_index.get(b".pdata".as_slice()) else { return (None, None) };
    let mut halves: [Half; 2] = [None, None];
    for (object, placements) in objects.iter().zip(&prepared.placements) {
        for (section, placement) in placements.iter().enumerate() {
            let header = &object.sections[section];
            let size = u64::from(header.contribution_size());
            if placement.dropped() || placement.folded || placement.out != out || size == 0 {
                continue;
            }
            let x64 = chunk_machine(object.header.machine, header.characteristics) == IMAGE_FILE_MACHINE_AMD64;
            let half = &mut halves[usize::from(x64)];
            let (start, end) = (placement.off, placement.off + size);
            *half = Some(half.map_or((out, start, end), |(out, s, e)| (out, s.min(start), e.max(end))));
        }
    }
    // The delay-load code's records are x64 ones, after the inputs'.
    if let Some(layout) = prepared.delay_layout.filter(|layout| layout.pdata == out) {
        let (start, end) = (layout.pdata_off, layout.pdata_off + prepared.delay_plan.dlls.len() as u64 * 12);
        let half = &mut halves[1];
        *half = Some(half.map_or((out, start, end), |(out, s, e)| (out, s.min(start), e.max(end))));
    }
    (halves[0], halves[1])
}

/// x64 code calls an ARM64EC function through the entry thunk its object's
/// `.hybmp$x` names, at an offset the linker writes ahead of the function,
/// where placement left room (`bald_pe_arm64ec_thunks`).
fn entry_thunks(
    objects: &[CoffObject<'_>],
    prepared: &Prepared<'_>,
) -> Result<Vec<(InputSectionRef, (InputSectionRef, u32))>> {
    let (thunks, _) = bald_pe_arm64ec_thunks::entry_thunks(objects)?;
    let padded = bald_pe_arm64ec_thunks::padded_functions(objects, &prepared.placements, &thunks)?;
    let mut functions: Vec<_> = padded.into_iter().collect();
    functions.sort_unstable();
    Ok(functions)
}

/// Where an input section lies: its output section (a merge's target) and
/// offset there.
fn position(prepared: &Prepared<'_>, input: InputSectionRef) -> (OutputSectionId, u64) {
    let placement = &prepared.placements[input.object().index()][input.section().index()];
    let merged = prepared.merged.get(placement.out.index()).copied().flatten();
    let (out, base) = merged.map_or((placement.out, 0), |merged| (merged.target, merged.offset));
    (out, base + placement.off)
}

/// The export table's key of export thunk `at`, no symbol's name.
fn export_key(at: usize) -> bstr::BString {
    format!("\0ec-export-thunk-{at}").into()
}
