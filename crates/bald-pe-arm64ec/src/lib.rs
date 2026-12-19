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
use bald_pe_write_types::OutputSectionId;

const REDIRECTION_SECTION: &[u8] = b".a64xrm";
/// One `chpe_range_entry`: the range's start RVA with its type in the low
/// bits, and its length.
const CODE_MAP_ENTRY: u64 = 8;
/// The redirection metadata's terminating entry, the only one without
/// export thunks.
const REDIRECTION_TERMINATOR: u64 = 8;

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
}

/// A non-empty contribution or a data output section, in image order:
/// (position of its output section in the image, offset in it, size, range).
type Item = (usize, u64, u64, Range);

impl Image {
    /// Reserve the code map at the end of `.rdata` and add the redirection
    /// section, once placement and the output order are final.
    pub fn reserve(objects: &[CoffObject<'_>], prepared: &mut Prepared<'_>) -> Result<Self> {
        ensure!(
            prepared.idata_section.is_none()
                && prepared.traditional_import.is_none()
                && prepared.delay_layout.is_none()
                && prepared.thunk_syms.is_empty(),
            bald_error::unsupported("an ARM64EC image that imports from DLLs is not supported yet")
        );
        entry_thunks(objects, prepared)?;
        let redirection = OutputSectionId::from_usize_unchecked(prepared.outsecs.len());
        prepared.outsecs.push(OutSec::unplaced(REDIRECTION_SECTION, 0x4000_0040, 4, REDIRECTION_TERMINATOR, true));
        prepared.out_index.insert(REDIRECTION_SECTION, redirection);
        // lld-link's place for it: after the standard data sections, before
        // `.rsrc`, `.reloc` and the sections it does not know.
        let before = |out: &OutSec| {
            matches!(
                out.name.as_slice(),
                b".text"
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
        let entries = runs(&items(objects, prepared)).count();
        let size = u64::try_from(entries).context("ARM64EC code map size overflows")? * CODE_MAP_ENTRY;
        let code_map = bald_pe_write_prepare::reserve_rdata(prepared, size)?;
        let (arm_pdata, x64_pdata) = pdata(objects, prepared);
        Ok(Self { code_map, entries, redirection, arm_pdata, x64_pdata })
    }

    fn code_map_rva(&self, prepared: &Prepared<'_>) -> u64 {
        prepared.outsecs[self.code_map.0.index()].rva + self.code_map.1
    }

    /// Define the CHPE metadata's symbols once layout assigned addresses.
    pub fn define<'a>(
        &self,
        objects: &[CoffObject<'_>],
        prepared: &Prepared<'a>,
        symbols: &mut Symbols<'a>,
        entry: &[u8],
    ) -> Result<()> {
        // x64 callers (the loader, for the entry point) reach an exported
        // ARM64EC function through an export thunk lld-link makes, which
        // Bald does not make yet.
        let arm64ec_code = |name: &[u8]| {
            let source = symbols.definitions.get(name).and_then(|def| def.source());
            source.is_some_and(|(object, symbol)| {
                section_index(objects[object].symbols[symbol].section_number)
                    .is_some_and(|section| Range::of_section(&objects[object], section) == Range::Arm64Ec)
            })
        };
        for export in prepared.export_requests.iter().filter(|export| !export.is_forwarder()) {
            if arm64ec_code(export.target_name()) {
                return Err(bald_error::unsupported(format!(
                    "exporting ARM64EC function `{}` is not supported yet: it needs an export thunk",
                    export.target_name()
                )));
            }
        }
        if !entry.is_empty() && arm64ec_code(entry) {
            return Err(bald_error::unsupported(format!(
                "an ARM64EC entry point (`{}`) is not supported yet: it needs an export thunk",
                String::from_utf8_lossy(entry)
            )));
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
            // Without export thunks the table of their ranges is empty.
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
        for (name, value) in [
            (b"__hybrid_code_map_count".as_slice(), self.entries as u64),
            (b"__x64_code_ranges_to_entry_points_count", 0),
            (b"__arm64x_redirection_metadata_count", 0),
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
        let items = items(objects, prepared);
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
        let at = usize::try_from(prepared.outsecs[self.code_map.0.index()].file_off + self.code_map.1)?;
        file.get_mut(at..at + table.len()).context("ARM64EC code map lies past the image")?.copy_from_slice(&table);
        let redirection = &prepared.outsecs[self.redirection.index()];
        let at = usize::try_from(redirection.file_off)?;
        file.get_mut(at..at + REDIRECTION_TERMINATOR as usize)
            .context("ARM64EC redirection metadata lies past the image")?
            .fill(0);
        sort_records::<8>(file, prepared, self.arm_pdata)?;
        sort_records::<12>(file, prepared, self.x64_pdata)?;
        Ok(self.x64_pdata.map_or([0, 0], |(out, start, end)| [prepared.outsecs[out.index()].rva + start, end - start]))
    }
}

/// Sort one half of `.pdata` by function start, as lld-link sorts each.
fn sort_records<const N: usize>(
    file: &mut [u8],
    prepared: &Prepared<'_>,
    range: Option<(OutputSectionId, u64, u64)>,
) -> Result<()> {
    let Some((out, start, end)) = range else { return Ok(()) };
    let size = end - start;
    ensure!(size.is_multiple_of(N as u64), "unexpected .pdata size: {size} is not a multiple of {N}");
    let at = usize::try_from(prepared.outsecs[out.index()].file_off + start)?;
    let bytes = file.get_mut(at..at + size as usize).context(".pdata lies past the image")?;
    bytes.as_chunks_mut::<N>().0.sort_by_key(|record| u32::from_le_bytes(record[..4].try_into().unwrap()));
    Ok(())
}

/// The image's non-empty contributions, and a data marker at the start of
/// each data section, in image order.
fn items(objects: &[CoffObject<'_>], prepared: &Prepared<'_>) -> Vec<Item> {
    let mut position = vec![None; prepared.outsecs.len()];
    for (at, out) in prepared.order.iter().enumerate() {
        position[out.index()] = Some(at);
    }
    let mut items: Vec<Item> = (prepared.order.iter().enumerate())
        .filter(|(_, out)| {
            let out = &prepared.outsecs[out.index()];
            out.size != 0 && !is_code_section(out.chars)
        })
        .map(|(at, _)| (at, 0, 0, Range::Data))
        .collect();
    for (object, placements) in objects.iter().zip(&prepared.placements) {
        for (section, placement) in placements.iter().enumerate() {
            if placement.dropped() || placement.folded {
                continue;
            }
            let header = &object.sections[section];
            let size = u64::from(header.contribution_size());
            let merged = prepared.merged.get(placement.out.index()).copied().flatten();
            let (out, base) = merged.map_or((placement.out, 0), |merged| (merged.target, merged.offset));
            if let Some(at) = position[out.index()].filter(|_| size != 0) {
                items.push((at, base + placement.off, size, Range::of_section(object, section)));
            }
        }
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
    (halves[0], halves[1])
}

/// x64 code calls an ARM64EC function through the entry thunk its object's
/// `.hybmp$x` names, at an offset the linker writes ahead of the function.
/// Bald does not write it yet: refuse an image whose live functions need one.
fn entry_thunks(objects: &[CoffObject<'_>], prepared: &Prepared<'_>) -> Result<()> {
    const ENTRY_THUNK: u32 = 1;
    for (object, placements) in objects.iter().zip(&prepared.placements) {
        if !bald_coff_types::is_arm64ec(object.header.machine) {
            continue;
        }
        for section in (0..object.sections.len()).filter(|&at| object.section_name_at(at) == b".hybmp$x") {
            for entry in object.section_data(&object.sections[section]).as_chunks::<12>().0 {
                let word = |at: usize| u32::from_le_bytes(entry[at..at + 4].try_into().unwrap());
                let live = object.symbols.get(word(0) as usize).is_some_and(|symbol| {
                    section_index(symbol.section_number)
                        .is_some_and(|at| placements.get(at).is_some_and(|placement| !placement.dropped()))
                });
                ensure!(
                    word(8) != ENTRY_THUNK || !live,
                    bald_error::unsupported(format!(
                        "{}: ARM64EC entry thunks (.hybmp$x) are not supported yet",
                        object.name
                    ))
                );
            }
        }
    }
    Ok(())
}

/// The index of a symbol's defining section, if it names one.
fn section_index(section_number: i32) -> Option<usize> {
    usize::try_from(section_number).ok()?.checked_sub(1)
}
