//! An ARM64EC image's imports (`bald_pe_arm64ec_imports`), laid out as
//! lld-link 23 lays them out. The import address tables start `.rdata`
//! (reserved before anything else is, `bald_pe_write_prepare`) and the
//! auxiliary ones end it; their copy follows `.idata`. Each function import's
//! ARM64EC and check thunks follow the ARM64EC code `.text` holds itself,
//! ahead of what merged into it; its x64 thunk follows the x64 code.
use anyhow::{Context, Result, ensure};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_coff::CoffObject;
use bald_coff_archive::ShortImport;
use bald_pe_arm64ec_imports::{CODE, ICALL_HELPER};
use bald_pe_arm64ec_order::{RANGE_ALIGNMENT, Range};
use bald_pe_image_layout::symbols::{ImportAddresses, Symbols};
use bald_pe_write_plan::{Def, IMAGE_REL_BASED_DIR64, OutSec};
use bald_pe_write_prepare::Prepared;
use bald_pe_write_types::{InputSectionRef, OutputSectionId};
use bstr::BString;
use rustc_hash::{FxHashMap, FxHashSet};

/// The auxiliary tables and their copy, merged into `.rdata` and after
/// `.idata` when the directories merge (lld-link's `.idata$9`, `.idata$a`).
const AUX_IAT: &[u8] = b".idata$9";
const AUX_COPY: &[u8] = b".idata$a";
const X64_THUNK: u64 = 6;
const X64_ALIGNMENT: u64 = 16;
const AUX_THUNK: u64 = 12;
const CHECK: u64 = 20;
/// A check thunk whose helper a branch cannot reach ends in a range
/// extension instead (`ImportThunkChunkARM64EC::extendRanges`).
const CHECK_EXTENDED: u64 = 28;
const BRANCH_REACH: i64 = 1 << 27;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    X64,
    Aux,
    Check,
}

struct Thunk {
    kind: Kind,
    import: usize,
    off: u64,
    size: u64,
}

struct Import {
    name: BString,
    code: bool,
    /// Its entry's offset in each of the tables.
    slot: u64,
}

pub struct Imports {
    imports: Vec<Import>,
    rdata: OutputSectionId,
    iat_size: u64,
    aux: OutputSectionId,
    copy: OutputSectionId,
    text: OutputSectionId,
    thunks: Vec<Thunk>,
    /// Each function import's exit thunk, by name.
    exits: FxHashMap<usize, BString>,
}

/// A `.text` contribution: its start (padding ahead of it included), offset,
/// end, range, and whether `.text` holds it itself (rather than a merge).
struct Contribution {
    start: u64,
    end: u64,
    range: Range,
    own: bool,
    align: u64,
}

/// Where the thunks go in `.text`, and how its contributions move for them.
struct TextLayout {
    /// The ARM64EC thunks' start, and how far the ARM64EC code after it moves.
    at: u64,
    shift: u64,
    /// How far the x64 code moves.
    x64_shift: u64,
    size: u64,
}

impl TextLayout {
    fn moved(&self, offset: u64, range: Range) -> u64 {
        match range {
            Range::Amd64 => offset + self.x64_shift,
            Range::Arm64Ec if offset >= self.at => offset + self.shift,
            Range::Data | Range::Arm64 | Range::Arm64Ec => offset,
        }
    }
}

impl Imports {
    /// Lay out the tables and thunks of the imports the link uses, which
    /// `library` lists in the order the link met them.
    pub fn reserve(
        objects: &[CoffObject<'_>],
        prepared: &mut Prepared<'_>,
        library: &[ShortImport],
        padded: &FxHashSet<InputSectionRef>,
    ) -> Result<Option<Self>> {
        ensure!(
            prepared.traditional_import.is_none()
                && !matches!(prepared.idata_section, Some(bald_pe_write_prepare::IdataSection::Mixed(_))),
            bald_error::unsupported("an ARM64EC image cannot import through an import library's .idata sections")
        );
        ensure!(
            prepared.delay_layout.is_none(),
            bald_error::unsupported("an ARM64EC image that delay-loads DLLs is not supported yet")
        );
        let names = std::mem::take(&mut prepared.thunk_syms);
        let plan = &prepared.idata_plan;
        if plan.iat_size == 0 {
            return Ok(None);
        }
        let mut seen = FxHashSet::default();
        let imports: Vec<Import> = (library.iter())
            .filter_map(|import| {
                let &slot = plan.slot_off.get(&import.name)?;
                seen.insert(import.name.as_slice()).then(|| Import {
                    name: import.name.clone(),
                    code: import.import_type == CODE,
                    slot,
                })
            })
            .collect();
        let wanted: FxHashSet<&[u8]> = names.iter().map(|name| name.as_slice()).collect();
        // Each function's thunks, in the order of the imports: its x64 one if
        // used, its ARM64EC one if used, and its check thunk.
        let mut thunks = Vec::new();
        for (at, import) in imports.iter().enumerate().filter(|(_, import)| import.code) {
            let aux = bald_pe_arm64ec_names::mangled(&import.name).is_some_and(|aux| wanted.contains(aux.as_slice()));
            for (kind, used) in
                [(Kind::X64, wanted.contains(import.name.as_slice())), (Kind::Aux, aux), (Kind::Check, true)]
            {
                let size = match kind {
                    Kind::X64 => X64_THUNK,
                    Kind::Aux => AUX_THUNK,
                    Kind::Check => CHECK,
                };
                if used {
                    thunks.push(Thunk { kind, import: at, off: 0, size });
                }
            }
        }
        let exits = bald_pe_arm64ec_thunks::import_exit_thunks(
            objects,
            imports.iter().filter(|import| import.code).map(|import| import.name.as_slice()),
        )?;
        let exits = (imports.iter().enumerate())
            .filter_map(|(at, import)| Some((at, BString::from(*exits.get(import.name.as_slice())?))))
            .collect();
        let iat_size = plan.iat_size;
        let rdata = *prepared.out_index.get(b".rdata".as_slice()).context("ARM64EC import tables lost .rdata")?;
        let text = text_section(prepared);
        place_thunks(objects, prepared, padded, text, &mut thunks)?;
        // The auxiliary tables end `.rdata`, a page of their own; their copy
        // follows `.idata`, as lld-link merges them.
        let aux = OutputSectionId::from_usize_unchecked(prepared.outsecs.len());
        prepared.outsecs.push(OutSec::unplaced(AUX_IAT, 0x4000_0040, RANGE_ALIGNMENT, iat_size, true));
        let copy = OutputSectionId::from_usize_unchecked(prepared.outsecs.len());
        prepared.outsecs.push(OutSec::unplaced(AUX_COPY, 0x4000_0040, 8, iat_size, true));
        if !prepared.reserves.is_empty() {
            prepared.reserves.extend([(0, 0), (0, 0)]);
        }
        let idata = prepared.deferred_merges.iter().position(|&(from, _)| from == b".idata");
        let copy_rule = idata.map_or((AUX_COPY, b".idata".as_slice()), |at| (AUX_COPY, prepared.deferred_merges[at].1));
        prepared.deferred_merges.insert(idata.map_or(prepared.deferred_merges.len(), |at| at + 1), copy_rule);
        prepared.deferred_merges.push((AUX_IAT, b".rdata"));
        Ok(Some(Self { imports, rdata, iat_size, aux, copy, text, thunks, exits }))
    }

    /// The thunks' code-map items: (output, offset, size, range).
    pub fn items(&self) -> impl Iterator<Item = (OutputSectionId, u64, u64, Range)> + '_ {
        self.thunks.iter().map(|thunk| {
            (self.text, thunk.off, thunk.size, if thunk.kind == Kind::X64 { Range::Amd64 } else { Range::Arm64Ec })
        })
    }

    fn rva(prepared: &Prepared<'_>, out: OutputSectionId) -> u64 {
        prepared.outsecs[out.index()].rva
    }

    /// Each import's entry in the regular tables, the auxiliary ones and
    /// their copy.
    fn entries(&self, prepared: &Prepared<'_>, import: &Import) -> [u64; 3] {
        [self.rdata, self.aux, self.copy].map(|out| Self::rva(prepared, out) + import.slot)
    }

    /// The import directory's entries: the import table and address tables.
    pub fn iat_directory(&self, prepared: &Prepared<'_>) -> [u64; 2] {
        [Self::rva(prepared, self.rdata), self.iat_size.next_multiple_of(RANGE_ALIGNMENT)]
    }

    /// The addresses the imports' names have (`bald_pe_arm64ec_imports`).
    pub fn addresses(&self, prepared: &Prepared<'_>) -> ImportAddresses {
        let idata_rva = prepared.idata_section.map_or(0, |section| Self::rva(prepared, section.id()));
        let (mut slots, mut thunks, mut x64_slots) = (FxHashMap::default(), FxHashMap::default(), FxHashMap::default());
        for import in &self.imports {
            let [iat, aux, copy] = self.entries(prepared, import);
            let name = &import.name;
            let (slot, other) = if import.code { (aux, iat) } else { (iat, aux) };
            slots.insert(name.clone(), slot);
            slots.insert(BString::from([b"aux_".as_slice(), name].concat()), other);
            thunks.insert(BString::from([b"__auximpcopy_".as_slice(), name].concat()), copy);
            if import.code {
                x64_slots.insert(name.clone(), iat);
            }
        }
        let text = Self::rva(prepared, self.text);
        // The auxiliary tables' entries, terminators too, are chunks of their own.
        let mut chunks: Vec<(u64, u64)> = (0..self.iat_size / 8)
            .flat_map(|at| [self.aux, self.copy].map(|out| (Self::rva(prepared, out) + at * 8, 8)))
            .collect();
        for thunk in &self.thunks {
            chunks.push((text + thunk.off, thunk.size));
            let name = &self.imports[thunk.import].name;
            let name = match thunk.kind {
                Kind::X64 => name.clone(),
                Kind::Aux => BString::from(bald_pe_arm64ec_names::mangled(name).unwrap_or_default()),
                Kind::Check => BString::from([b"__impchk_".as_slice(), name].concat()),
            };
            thunks.insert(name, text + thunk.off);
        }
        ImportAddresses { idata_rva, slots, thunks, x64_slots, chunks }
    }

    /// The CHPE metadata's auxiliary tables.
    pub fn define<'a>(&self, prepared: &Prepared<'a>, symbols: &mut Symbols<'a>) {
        for (name, out) in
            [(b"__hybrid_auxiliary_iat".as_slice(), self.aux), (b"__hybrid_auxiliary_iat_copy", self.copy)]
        {
            let def = Def::synthetic(Self::rva(prepared, out), prepared.canonical(out));
            symbols.replace_definition(name, def);
        }
    }

    /// Write the tables and thunks, returning the base relocations of the
    /// auxiliary tables' entries.
    pub fn write(
        &self,
        file: &mut [u8],
        prepared: &Prepared<'_>,
        symbols: &Symbols<'_>,
        image_base: u64,
    ) -> Result<Vec<(u64, u16)>> {
        let section = |out: OutputSectionId| &prepared.outsecs[out.index()];
        let mut put = |at: u64, bytes: &[u8]| -> Result<()> {
            let at = usize::try_from(at)?;
            file.get_mut(at..at + bytes.len())
                .context("ARM64EC import table lies past the image")?
                .copy_from_slice(bytes);
            Ok(())
        };
        let idata = prepared.idata_section.context("ARM64EC imports lost their table")?.id();
        let (table, iat) =
            bald_pe_import::write_detached(&prepared.idata_plan, section(idata).rva, section(self.rdata).rva)?;
        put(section(idata).file_off, &table)?;
        put(section(self.rdata).file_off, &iat)?;
        let text = section(self.text);
        let helper = symbols.definitions.get(ICALL_HELPER).map(|def| def.rva);
        let mut relocations = Vec::new();
        for thunk in &self.thunks {
            let import = &self.imports[thunk.import];
            let [iat, aux, copy] = self.entries(prepared, import);
            let rva = text.rva + thunk.off;
            let mut code = [0u8; CHECK_EXTENDED as usize];
            let code = &mut code[..thunk.size as usize];
            match thunk.kind {
                Kind::X64 => bald_pe_write_reloc::imports::write_import_thunk(code, false, rva, iat)?,
                Kind::Aux => bald_pe_write_reloc::imports::write_import_thunk(code, true, rva, aux)?,
                Kind::Check => {
                    let helper = helper.with_context(|| {
                        bald_error::resolution(bald_pe_names::undefined_symbol(ICALL_HELPER, None, false, false))
                    })?;
                    let exit = self.exits.get(&thunk.import).and_then(|exit| symbols.definitions.get(exit.as_slice()));
                    check_thunk(code, rva, iat, exit.map_or(0, |exit| exit.rva), helper)?;
                    // Each auxiliary entry starts out at its check thunk.
                    for at in [aux, copy] {
                        relocations.push((at, IMAGE_REL_BASED_DIR64));
                        let out = if at == aux { self.aux } else { self.copy };
                        put(section(out).file_off + import.slot, &(image_base + rva).to_le_bytes())?;
                    }
                }
            }
            put(text.file_off + thunk.off, code)?;
        }
        Ok(relocations)
    }
}

/// `.text`, made if the image has none.
fn text_section(prepared: &mut Prepared<'_>) -> OutputSectionId {
    if let Some(&text) = prepared.out_index.get(b".text".as_slice()) {
        return text;
    }
    let text = OutputSectionId::from_usize_unchecked(prepared.outsecs.len());
    prepared.outsecs.push(OutSec::unplaced(b".text", 0x6000_0020, 16, 0, true));
    prepared.out_index.insert(b".text", text);
    prepared.order.insert(0, text);
    if !prepared.reserves.is_empty() {
        prepared.reserves.push((0, 0));
    }
    text
}

/// Give the thunks their offsets in `.text`, and move its contributions to
/// make room: the ARM64EC ones `.text` does not hold itself by the room the
/// ARM64EC thunks take, the x64 ones to the page after the ARM64EC code.
fn place_thunks(
    objects: &[CoffObject<'_>],
    prepared: &mut Prepared<'_>,
    padded: &FxHashSet<InputSectionRef>,
    text: OutputSectionId,
    thunks: &mut [Thunk],
) -> Result<()> {
    let mut contributions = Vec::new();
    for (oi, (object, placements)) in objects.iter().zip(&prepared.placements).enumerate() {
        for (si, placement) in placements.iter().enumerate() {
            let header = &object.sections[si];
            let size = u64::from(header.contribution_size());
            if placement.dropped() || placement.folded || placement.out != text || size == 0 {
                continue;
            }
            let pad = if padded.contains(&InputSectionRef::from_indices_unchecked(oi, si)) {
                bald_pe_arm64ec_thunks::OFFSET_SIZE
            } else {
                0
            };
            contributions.push(Contribution {
                start: placement.off - pad,
                end: placement.off + size,
                range: Range::of_section(object, si),
                own: bald_pe_write_plan::canonical(object.section_name_at(si)) == b".text",
                align: bald_coff_types::align_of_characteristics(header.characteristics),
            });
        }
    }
    // Range-extension thunk islands go with the code they follow.
    contributions.sort_unstable_by_key(|c| (c.start, c.end));
    let island_of = |offset: u64, contributions: &[Contribution]| {
        let before = contributions.partition_point(|c| c.start <= offset).checked_sub(1)?;
        let owner = &contributions[before];
        Some((owner.range, owner.own))
    };
    let mut islands: Vec<u64> =
        prepared.arm64_range_thunks.values().filter(|thunk| thunk.out == text).map(|thunk| thunk.off).collect();
    islands.sort_unstable();
    islands.dedup();
    let islands: Vec<Contribution> = (islands.into_iter())
        .filter_map(|start| {
            let (range, own) = island_of(start, &contributions)?;
            Some(Contribution { start, end: start + 12, range, own, align: 4 })
        })
        .collect();
    let owners: Vec<(u64, Range, bool)> =
        islands.iter().map(|island| (island.start, island.range, island.own)).collect();
    contributions.extend(islands);
    let helper = bald_pe_arm64ec_thunks::definitions(objects, &prepared.placements, [ICALL_HELPER])
        .get(ICALL_HELPER)
        .map(|&(section, value, _)| {
            let (out, offset) = position(prepared, section);
            let range = Range::of_section(&objects[section.object().index()], section.section().index());
            (out, offset + u64::from(value), range)
        });
    // A check thunk out of its helper's reach is extended, which moves what
    // follows: until none more is.
    let layout = loop {
        let layout = text_layout(&contributions, prepared.outsecs[text.index()].size, thunks);
        let mut extended = false;
        if let Some((out, helper, range)) = helper.filter(|&(out, ..)| out == text) {
            let helper = layout.moved(helper, range) as i64;
            for thunk in thunks.iter_mut().filter(|thunk| thunk.kind == Kind::Check && thunk.size == CHECK) {
                let reach = helper - (thunk.off as i64 + 16);
                if !(-BRANCH_REACH..BRANCH_REACH).contains(&reach) {
                    debug_assert_eq!(out, text);
                    thunk.size = CHECK_EXTENDED;
                    extended = true;
                }
            }
        }
        if !extended {
            break layout;
        }
    };
    // What `.text` holds itself stays ahead of the thunks, empty or not.
    for (object, placements) in objects.iter().zip(&mut prepared.placements) {
        for (si, placement) in placements.iter_mut().enumerate() {
            let own = || bald_pe_write_plan::canonical(object.section_name_at(si)) == b".text";
            let range = Range::of_section(object, si);
            if !placement.dropped() && placement.out == text && !(range == Range::Arm64Ec && own()) {
                placement.off = layout.moved(placement.off, range);
            }
        }
    }
    for thunk in prepared.arm64_range_thunks.values_mut().filter(|thunk| thunk.out == text) {
        let at = owners.partition_point(|&(start, ..)| start <= thunk.off).saturating_sub(1);
        if let Some(&(_, range, own)) = owners.get(at)
            && !(range == Range::Arm64Ec && own)
        {
            thunk.off = layout.moved(thunk.off, range);
        }
    }
    let section = &mut prepared.outsecs[text.index()];
    section.size = layout.size;
    section.align = section.align.max(4);
    section.has_raw = true;
    section.initialized_size = None;
    Ok(())
}

/// Where the thunks go and the contributions move, the thunks' offsets set.
fn text_layout(contributions: &[Contribution], size: u64, thunks: &mut [Thunk]) -> TextLayout {
    let of = |range: Range| contributions.iter().filter(move |c| c.range == range);
    let x64_start = of(Range::Amd64).map(|c| c.start).min();
    // The ARM64EC thunks follow the ARM64EC code `.text` holds itself; with
    // none, they start that range, or start one of their own.
    let at = (of(Range::Arm64Ec).filter(|c| c.own).map(|c| c.end).max())
        .or_else(|| of(Range::Arm64Ec).map(|c| c.start).min())
        .or(x64_start)
        .unwrap_or(if size == 0 { 0 } else { size.next_multiple_of(RANGE_ALIGNMENT) })
        .next_multiple_of(4);
    let mut cursor = at;
    for thunk in thunks.iter_mut().filter(|thunk| thunk.kind != Kind::X64) {
        thunk.off = cursor;
        cursor += thunk.size;
    }
    let followers = || of(Range::Arm64Ec).filter(|c| c.start >= at && !c.own);
    let shift = followers().map(|c| c.start).min().map_or(0, |first| {
        let alignment = followers().map(|c| c.align).max().unwrap_or(1);
        cursor.saturating_sub(first).next_multiple_of(alignment)
    });
    let ec_end = (of(Range::Arm64Ec).map(|c| if c.start >= at && !c.own { c.end + shift } else { c.end }))
        .chain((cursor > at).then_some(cursor))
        .max();
    let x64_shift = match (x64_start, ec_end) {
        (Some(start), Some(end)) => end.next_multiple_of(RANGE_ALIGNMENT).saturating_sub(start),
        _ => 0,
    };
    // Whatever else `.text` ends with stays, unless the code moved over it.
    let end = (contributions.iter().map(|c| match c.range {
        Range::Amd64 => c.end + x64_shift,
        Range::Arm64Ec if c.start >= at && !c.own => c.end + shift,
        Range::Data | Range::Arm64 | Range::Arm64Ec => c.end,
    }))
    .chain(ec_end)
    .chain((shift == 0 && x64_shift == 0).then_some(size))
    .max()
    .unwrap_or(0);
    // The x64 thunks follow the x64 code, or start a range of their own.
    let x64_at = match x64_start {
        Some(_) => end.next_multiple_of(X64_ALIGNMENT),
        None if end == 0 => 0,
        None => end.next_multiple_of(RANGE_ALIGNMENT),
    };
    let mut x64_end = end;
    for (index, thunk) in thunks.iter_mut().filter(|thunk| thunk.kind == Kind::X64).enumerate() {
        thunk.off = x64_at + index as u64 * X64_ALIGNMENT;
        x64_end = thunk.off + thunk.size;
    }
    TextLayout { at, shift, x64_shift, size: x64_end.max(end) }
}

/// A check thunk at `rva`: it loads the regular table's entry `iat` and the
/// exit thunk's address, and goes to the call helper, by a branch or, out of
/// its reach, a range extension.
fn check_thunk(code: &mut [u8], rva: u64, iat: u64, exit: u64, helper: u64) -> Result<()> {
    let page = |target: u64, at: u64| ((target >> 12) as i64) - ((at >> 12) as i64);
    let adrp = |register: u32, target: u64, at: u64| {
        bald_aarch64_encoding::patch_adr(0x9000_0000 | register, page(target, at))
    };
    let add = |register: u32, target: u64| {
        bald_aarch64_encoding::patch_field(0x9100_0000 | register << 5 | register, 10, 12, (target & 0xfff) as u32)
    };
    ensure!(iat.is_multiple_of(8), "ARM64EC import table entry is not eight-byte aligned");
    let ldr = bald_aarch64_encoding::patch_field(0xf940_016b, 10, 12, ((iat & 0xfff) >> 3) as u32);
    let mut words = vec![adrp(11, iat, rva), ldr, adrp(10, exit, rva + 8), add(10, exit)];
    let reach = helper as i64 - (rva as i64 + 16);
    if code.len() as u64 == CHECK {
        ensure!((-BRANCH_REACH..BRANCH_REACH).contains(&reach), "ARM64EC check thunk cannot reach its call helper");
        words.push(bald_aarch64_encoding::patch_field(0x1400_0000, 0, 26, (reach >> 2) as u32 & 0x03ff_ffff));
    } else {
        words.extend([adrp(16, helper, rva + 16), add(16, helper), 0xd61f_0200]);
    }
    for (at, word) in words.into_iter().enumerate() {
        Le::put_at::<u32>(code, at * 4, word);
    }
    Ok(())
}

/// Where an input section lies: its output section (a merge's target) and
/// offset there.
fn position(prepared: &Prepared<'_>, input: InputSectionRef) -> (OutputSectionId, u64) {
    let placement = &prepared.placements[input.object().index()][input.section().index()];
    let merged = prepared.merged.get(placement.out.index()).copied().flatten();
    let (out, base) = merged.map_or((placement.out, 0), |merged| (merged.target, merged.offset));
    (out, base + placement.off)
}
