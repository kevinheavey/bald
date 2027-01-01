use bald_binary_read::endian::{ByteOrder, Le};
use bald_cache_codec::{Cursor, write_blob as blob, write_usize as put};
use bald_coff::CoffObject;
use bald_coff_types::{
    IMAGE_FILE_MACHINE_AMD64, IMAGE_FILE_MACHINE_ARM64, IMAGE_FILE_MACHINE_I386, IMAGE_REL_AMD64_ADDR32NB,
    IMAGE_REL_AMD64_REL32, IMAGE_REL_AMD64_REL32_5, IMAGE_REL_AMD64_SECREL, IMAGE_REL_AMD64_SECTION,
    IMAGE_REL_ARM64_ADDR32, IMAGE_REL_ARM64_ADDR64, IMAGE_REL_ARM64_BRANCH26, IMAGE_REL_I386_REL32, IMAGE_SCN_CNT_CODE,
    IMAGE_SCN_CNT_UNINITIALIZED_DATA, IMAGE_SYM_CLASS_STATIC, SectionHeader,
};
use bald_failure::Failure::{self, DoesNotFit, Unproven};
use bald_pdb_incremental::incremental;
use bald_pe_comdat::Comdat;
use bald_pe_image_layout::symbols::{ImportAddresses, Symbols};
use bald_pe_reloc_field::RelocInput;
use bald_pe_relocation_routing::relocation_window;
use bald_pe_resolve_target::{RelocTargetContext, resolve_target};
use bald_pe_write_plan::{self as plan, Def, OutSec, Placement};
use bald_pe_write_prepare::Prepared;
use bald_pe_write_reloc::apply_reloc_with_weak;
use bald_pe_write_types::OutputSectionId;
use rustc_hash::{FxHashMap, FxHashSet};
struct Reloc {
    call: bool,
    symbol: usize,
    kind: u16,
    absolute: bool,
    rva: u64,
    place: Place,
}
#[derive(Clone, Copy, Debug, PartialEq)]
enum Place {
    Section { offset: u64, number: u16 },
    NumberOnly(u16),
    None,
}
impl Place {
    fn offset(self) -> Option<u64> {
        if let Self::Section { offset, .. } = self { Some(offset) } else { None }
    }
    fn number(self) -> Option<u16> {
        if let Self::Section { number, .. } | Self::NumberOnly(number) = self { Some(number) } else { None }
    }
    fn read(kind: u16, absolute: bool, offset: usize, number: usize) -> Option<Self> {
        let section_number = matches!(kind, 10 | 13);
        if number == usize::MAX {
            return (offset == usize::MAX && !section_number).then_some(Self::None);
        }
        let number = u16::try_from(number).ok()?;
        if offset == usize::MAX {
            return section_number.then_some(Self::NumberOnly(number));
        }
        (!absolute).then_some(Self::Section { offset: offset as u64, number })
    }
}
struct Section {
    placement: Placement,
    len: usize,
    capacity: usize,
    editable: bool,
    debug: bool,
    fill: u32,
    chunks: Vec<(usize, usize, usize)>,
    relocs: Vec<Reloc>,
    protected: Vec<(usize, usize)>,
    /// What `shape` proves about this section, so a mismatch can name it.
    proof: [u8; 16],
}
pub struct Context {
    sections: Vec<Section>,
    outputs: Vec<OutSec>,
    locals: Vec<u64>,
    defs: Vec<Option<(u64, OutputSectionId)>>,
    publics: Vec<usize>,
    /// GNU ld's rule for PDB public functions (`ModuleMetadata::code_publics`).
    code_publics: bool,
    image_base: u64,
    source_path: String,
    proof: [u8; 16],
}
fn hash(bytes: &[u8]) -> u128 {
    twox_hash::XxHash3_128::oneshot(bytes)
}
fn is(name: &[u8], prefix: &[u8]) -> bool {
    name == prefix || name.strip_prefix(prefix).is_some_and(|v| v.starts_with(b"$"))
}
fn pc_relative(machine: u16, kind: u16) -> bool {
    match machine {
        IMAGE_FILE_MACHINE_I386 => kind == IMAGE_REL_I386_REL32,
        IMAGE_FILE_MACHINE_AMD64 => {
            matches!(kind, IMAGE_REL_AMD64_REL32..=IMAGE_REL_AMD64_REL32_5)
                || matches!(kind, IMAGE_REL_AMD64_ADDR32NB | IMAGE_REL_AMD64_SECTION | IMAGE_REL_AMD64_SECREL)
        }
        IMAGE_FILE_MACHINE_ARM64 => !matches!(kind, IMAGE_REL_ARM64_ADDR64 | IMAGE_REL_ARM64_ADDR32),
        _ => false,
    }
}
// Only recognized call instructions may introduce references. Their targets
// must already have a retained binding, and each original call edge stays live.
fn call(machine: u16, bytes: &[u8], at: usize, kind: u16) -> bool {
    match machine {
        IMAGE_FILE_MACHINE_I386 if kind == IMAGE_REL_I386_REL32 => {
            at > 0 && matches!(bytes.get(at - 1), Some(0xe8 | 0xe9))
        }
        IMAGE_FILE_MACHINE_AMD64 if kind == IMAGE_REL_AMD64_REL32 => {
            at.checked_sub(1).and_then(|i| bytes.get(i)) == Some(&0xe8)
                || at.checked_sub(2).and_then(|i| bytes.get(i..at)) == Some(&[0xff, 0x15])
        }
        IMAGE_FILE_MACHINE_ARM64 if kind == IMAGE_REL_ARM64_BRANCH26 => bytes
            .get(at..at.saturating_add(4))
            .is_some_and(|b| u32::from_le_bytes(b.try_into().unwrap()) & 0xfc000000 == 0x94000000),
        _ => false,
    }
}
// Preserve the first binding in object order for calls added by an edit.
// Indices let prepare update section lengths without borrowing the entire context.
type Bindings = FxHashMap<(usize, u16), (usize, usize)>;

// Calls often reuse a few bindings. Ignore the first eight comparisons
// per lookup and index only after a full section's worth of extra work.
fn local_bindings<'a>(relocs: &'a [Reloc]) -> impl FnMut((usize, u16)) -> Option<&'a Reloc> {
    let mut budget = relocs.len();
    let mut index = FxHashMap::default();
    move |key| {
        if relocs.len() <= 48 {
            return relocs.iter().find(|r| (r.symbol, r.kind) == key);
        }
        if !index.is_empty() {
            return index.get(&key).copied();
        }
        if budget != 0 {
            let found = relocs.iter().position(|r| (r.symbol, r.kind) == key);
            let scanned = found.map_or(relocs.len(), |i| i + 1);
            budget = budget.saturating_sub(scanned.saturating_sub(8));
            return found.map(|i| &relocs[i]);
        }
        index.reserve(relocs.len());
        for r in relocs {
            index.entry((r.symbol, r.kind)).or_insert(r);
        }
        index.get(&key).copied()
    }
}

pub fn prove_header(out: &mut Vec<u8>, o: &CoffObject<'_>) {
    for n in [
        o.header.machine as usize,
        o.header.number_of_sections as usize,
        o.header.number_of_symbols as usize,
        o.header.size_of_optional_header as usize,
        o.header.characteristics as usize,
    ] {
        put(out, n);
    }
}
/// Appends proved header fields; `size` is raw size or patchable capacity.
pub fn prove_section(out: &mut Vec<u8>, s: &SectionHeader, size: usize) {
    for n in [
        size,
        s.virtual_size as usize,
        s.virtual_address as usize,
        s.characteristics as usize,
        s.number_of_line_numbers as usize,
    ] {
        put(out, n);
    }
}
/// Proves symbols and aux records. `section_aux` receives section indices and aux
/// records, blanking length/checksum fields editable by a patch or C13 range.
pub fn prove_symbols(
    out: &mut Vec<u8>,
    o: &CoffObject<'_>,
    mut section_aux: impl FnMut(usize, &mut [u8]) -> Result<(), Failure>,
) -> Result<(), Failure> {
    let mut i = 0;
    while i < o.symbols.len() {
        let sym = &o.symbols.at(i);
        blob(out, o.symbol_name(sym));
        for n in [
            sym.value as usize,
            sym.section_number as u32 as usize,
            sym.sym_type as usize,
            sym.storage_class as usize,
            sym.aux_count as usize,
        ] {
            put(out, n);
        }
        if sym.aux_count != 0 {
            let first = o.first_aux_record(i).ok_or(Unproven)?;
            let at = (first.as_ptr() as usize).checked_sub(o.data.as_ptr() as usize).ok_or(DoesNotFit)?;
            let end = at.checked_add(first.len() * sym.aux_count as usize).ok_or(DoesNotFit)?;
            let mut aux = o.data.get(at..end).ok_or(Unproven)?.to_vec();
            if sym.storage_class == IMAGE_SYM_CLASS_STATIC
                && sym.value == 0
                && sym.sym_type == 0
                && sym.aux_count == 1
                && sym.section_number > 0
            {
                section_aux(sym.section_number as usize - 1, &mut aux)?;
            }
            blob(out, &aux);
        }
        i += 1 + sym.aux_count as usize;
    }
    Ok(())
}
/// Returns header/symbol and section proofs, or why the object cannot patch.
fn shape(
    o: &CoffObject<'_>,
    c: &Context,
    previous: Option<&Bindings>,
) -> Result<([u8; 16], Vec<[u8; 16]>), &'static str> {
    const RANGE: &str = "a relocation or symbol is out of range";
    if o.sections.len() != c.sections.len() {
        return Err("its section count changed");
    }
    if o.symbols.len() != c.locals.len() {
        return Err("its symbol count changed");
    }
    let mut head = Vec::from(b"pe-debug-bindings".as_slice());
    prove_header(&mut head, o);
    let mut proofs = Vec::with_capacity(o.sections.len());
    let mut out = Vec::new();
    for (si, s) in o.sections.iter().enumerate() {
        if si > 0 {
            proofs.push(hash(&out).to_le_bytes());
            out.clear();
        }
        let cached = &c.sections[si];
        let bytes = o.section_data(s);
        blob(&mut out, o.section_name_at(si));
        let size = if cached.debug {
            0
        } else if cached.editable {
            let capacity =
                if is(o.section_name_at(si), b".pdata") { bytes.len() } else { plan::incremental_slot(o, si) as usize };
            if bytes.is_empty() {
                return Err("an editable section became empty");
            }
            if capacity != cached.capacity {
                return Err("a section outgrew its slot");
            }
            capacity
        } else {
            blob(&mut out, &hash(bytes).to_le_bytes());
            s.size_of_raw_data as usize
        };
        prove_section(&mut out, s, size);
        if cached.debug {
            continue;
        }
        let mut bindings = Vec::new();
        let mut calls = FxHashSet::default();
        for r in o.relocs(si) {
            if cached.editable && call(o.header.machine, bytes, r.virtual_address as usize, r.rtype) {
                // A fresh record took its required calls from this very input.
                if let Some(known) = previous {
                    let key = (r.symbol.index(), r.rtype);
                    if !known.contains_key(&key) {
                        return Err("it calls a symbol the last link did not bind");
                    }
                    calls.insert(key);
                }
                continue;
            }
            bindings.push((r.symbol.index(), r.rtype));
            if !cached.editable || !pc_relative(o.header.machine, r.rtype) {
                put(&mut out, r.virtual_address as usize);
                if cached.editable {
                    let at = r.virtual_address as usize;
                    let (start, end) = relocation_window(o.header.machine, r.rtype, at, bytes.len());
                    blob(&mut out, bytes.get(start..end).ok_or(RANGE)?);
                }
            }
        }
        let mut required: Vec<_> = cached.relocs.iter().filter(|r| r.call).map(|r| (r.symbol, r.kind)).collect();
        required.sort_unstable();
        required.dedup();
        if previous.is_some() && required.iter().any(|r| !calls.contains(r)) {
            return Err("it no longer makes a call the last link bound");
        }
        bindings.sort_unstable();
        for pairs in [required, bindings] {
            put(&mut out, pairs.len());
            for (sym, kind) in pairs {
                put(&mut out, sym);
                put(&mut out, kind as usize);
            }
        }
        for &(a, b) in &cached.protected {
            blob(&mut out, bytes.get(a..b).ok_or(RANGE)?);
        }
    }
    if !o.sections.is_empty() {
        proofs.push(hash(&out).to_le_bytes());
    }
    prove_symbols(&mut head, o, |section, aux| {
        let s = c.sections.get(section).ok_or(Unproven)?;
        if s.editable || s.debug {
            let aux = aux.first_chunk_mut::<12>().ok_or(Unproven)?;
            aux[..4].copy_from_slice(&(if s.debug { 0 } else { s.capacity as u32 }).to_le_bytes());
            aux[8..].fill(0);
            if s.debug || o.sections[section].characteristics & IMAGE_SCN_CNT_CODE != 0 {
                aux[4..6].fill(0);
            }
        }
        Ok(())
    })
    .map_err(|_| RANGE)?;
    Ok((hash(&head).to_le_bytes(), proofs))
}
fn apply(o: &CoffObject<'_>, si: usize, c: &Context, previous: Option<&Bindings>) -> Option<Vec<u8>> {
    let section = &c.sections[si];
    let out = &c.outputs[section.placement.out.index()];
    let input = o.section_data(o.sections.get(si)?);
    let mut bytes = input.to_vec();
    let mut bases = Vec::new();
    let mut local = previous.map(|_| local_bindings(&section.relocs));
    for (i, r) in o.relocs(si).enumerate() {
        let target = if let Some(local) = &mut local {
            let key = (r.symbol.index(), r.rtype);
            local(key).or_else(|| {
                if !call(o.header.machine, input, r.virtual_address as usize, r.rtype) {
                    return None;
                }
                let &(si, ri) = previous?.get(&key)?;
                Some(&c.sections[si].relocs[ri])
            })?
        } else {
            // Recording just resolved every editable relocation in input order.
            &section.relocs[i]
        };
        apply_reloc_with_weak(
            &mut bytes,
            &RelocInput {
                machine: o.header.machine,
                field: r.virtual_address as usize,
                rtype: r.rtype,
                target_absolute: target.absolute,
                target_rva: target.rva,
                target_section_offset: target.place.offset(),
                target_section_number: target.place.number(),
                site_rva: out.rva + section.placement.off + u64::from(r.virtual_address),
                image_base: c.image_base,
            },
            &mut bases,
            || {
                o.sections[si].characteristics & bald_coff_types::IMAGE_SCN_CNT_CODE != 0
                    && o.weak_fallback_index(r.symbol).and_then(|index| o.symbols.get(index.index())).is_some_and(
                        |fallback| {
                            fallback.section_number == bald_coff_types::IMAGE_SYM_ABSOLUTE && fallback.value == 0
                        },
                    )
            },
        )
        .ok()?;
    }
    Some(bytes)
}
/// What [`Context::encode`] records of an object, or nothing if it cannot be patched.
#[expect(clippy::too_many_arguments)]
pub fn record(
    oi: usize,
    o: &CoffObject<'_>,
    p: &Prepared<'_>,
    symbols: &Symbols<'_>,
    imports: &ImportAddresses,
    opts: &plan::PeOptions,
    image: &[u8],
    protected: Option<usize>,
    state: &[u8],
) -> Option<Context> {
    let has_pdb = p.debug_plan.as_ref().is_some_and(|p| p.has_pdb());
    if has_pdb && state.is_empty() {
        return None;
    }
    let locals = symbols.local_rvas.object(oi, o, &p.placements[oi])?;
    let mut c = Context {
        sections: Vec::with_capacity(o.sections.len()),
        outputs: p.outsecs.clone(),
        locals: (0..locals.len()).map(|index| locals.get(index).unwrap_or(bald_pe_write_plan::NO_RVA)).collect(),
        defs: Vec::with_capacity(o.symbols.len()),
        publics: Vec::new(),
        code_publics: opts.gnu_symbols,
        image_base: opts.image.base,
        source_path: opts.pdb_source_path.clone().unwrap_or_default(),
        proof: [0; 16],
    };
    for (i, s) in o.symbols.iter().enumerate() {
        let def = symbols.definitions.get(o.symbol_name(&s));
        c.defs.push(def.map(|d| (d.rva, d.out)));
        if def.is_some_and(|d| d.is_source(oi, i)) {
            c.publics.push(i);
        }
    }
    if let Some(indices) = &symbols.public_sources {
        c.publics = indices[oi].clone();
    }
    let targets = RelocTargetContext {
        local_rvas: locals,
        placements: &p.placements[oi],
        comdats: &p.comdats[oi],
        ..symbols.name_context(p, imports)
    };
    if has_pdb {
        bald_pe_debug_relocations::record_missing(o, &targets, &p.outsecs, &mut c.defs).ok()?;
    }
    let data_end = symbols.definitions.get(b"__data_end__");
    for (si, sh) in o.sections.iter().enumerate() {
        let name = o.section_name_at(si);
        let placement = p.placements[oi][si];
        let output = &p.outsecs[placement.out.index()];
        let sensitive =
            matches!(p.comdats[oi][si],Some(Comdat::Leader { selection, .. }) if selection.content_sensitive());
        let editable = !sensitive
            && !placement.dropped()
            && !placement.folded
            && sh.size_of_raw_data != 0
            && sh.characteristics & IMAGE_SCN_CNT_UNINITIALIZED_DATA == 0
            && [b".text".as_slice(), b".data", b".rdata", b".xdata", b".pdata"].iter().any(|prefix| is(name, prefix))
            // Its size places the name that ends `.data` under ld.lld.
            && data_end.is_none_or(|end| end.rva != output.rva + placement.off + u64::from(sh.size_of_raw_data));
        // `.debug$H` holds the compiler's type-record hashes, which no link
        // output reads; it changes whenever `.debug$T` does.
        let debug = has_pdb && !sensitive && matches!(name, b".debug$S" | b".debug$T" | b".debug$P" | b".debug$H");
        let len = sh.size_of_raw_data as usize;
        let capacity = if editable && !is(name, b".pdata") { plan::incremental_slot(o, si) as usize } else { len };
        let mut relocs = Vec::with_capacity(if editable { o.relocs(si).len() } else { 0 });
        if editable {
            for r in o.relocs(si) {
                let symbol = o.symbols.get(r.symbol.index())?;
                // Ignored MinGW locals need GNU/LLD-specific field and loader
                // fixups; the ordinary target-only patch format cannot encode
                // that policy. Replan these rare edits instead of recording a
                // COMDAT twin which the full writer deliberately does not use.
                if !opts.lld_link
                    && opts.image.machine == IMAGE_FILE_MACHINE_I386
                    && bald_pe_resolve_target::ignored_local(&symbol, &p.placements[oi])
                {
                    return None;
                }
                let target =
                    resolve_target(o, &symbol, r.symbol, &targets, bald_pe_resolve_target::DiscardedLocal::Winner)
                        .ok()?;
                if p.merged_tls.is_some() && bald_pe_write_reloc::section_relative(o.header.machine, r.rtype) {
                    return None;
                }
                let place = if let Some(id) = target.out() {
                    Place::Section {
                        offset: target.rva.checked_sub(p.outsecs[id.index()].rva)?,
                        number: p.outsecs[id.index()].number(),
                    }
                } else if matches!(r.rtype, 10 | 13) {
                    Place::NumberOnly((p.order.len() as u16).wrapping_add(1))
                } else {
                    Place::None
                };
                relocs.push(Reloc {
                    call: sh.characteristics & IMAGE_SCN_CNT_CODE != 0
                        && call(o.header.machine, o.section_data(sh), r.virtual_address as usize, r.rtype),
                    symbol: r.symbol.index(),
                    kind: r.rtype,
                    absolute: target.absolute(),
                    rva: target.rva,
                    place,
                });
            }
        }
        let at = (output.file_off + placement.off) as usize;
        let mut windows = Vec::new();
        if editable
            && let Some(protected) = protected
            && protected < at + len
            && protected + 4 > at
        {
            windows.push((protected.saturating_sub(at), (protected + 4).min(at + len) - at));
        }
        let chunks = if editable { vec![(0, at, capacity)] } else { Vec::new() };
        c.sections.push(Section {
            placement,
            len,
            capacity,
            editable,
            debug,
            fill: if output.chars & IMAGE_SCN_CNT_CODE == 0 {
                0
            } else if p.arm64 {
                0xd4200020
            } else {
                0xcccccccc
            },
            chunks,
            relocs,
            protected: windows,
            proof: [0; 16],
        });
    }
    // .pdata is sorted after relocation. Match each original record by its
    // unique begin RVA and complete relocated predecessor; duplicates veto reuse.
    for si in 0..o.sections.len() {
        if !c.sections[si].editable || !is(o.section_name_at(si), b".pdata") {
            continue;
        }
        let raw = apply(o, si, &c, None)?;
        let width = if p.arm64 { 8 } else { 12 };
        if !raw.len().is_multiple_of(width) {
            return None;
        }
        let out_index = c.sections[si].placement.out.index();
        let out = &c.outputs[out_index];
        let size = p.reserves.get(out_index).filter(|reserve| reserve.1 != 0).map_or(out.size, |reserve| reserve.0);
        let all = image.get(out.file_off as usize..(out.file_off + size) as usize)?;
        if !all.len().is_multiple_of(width) {
            return None;
        }
        let key = |record: &[u8]| Le::get_at::<u32>(record, 0);
        let count = all.len() / width;
        let mut chunks = Vec::new();
        for (i, record) in raw.chunks_exact(width).enumerate() {
            let begin = key(record);
            let mut lo = 0;
            let mut hi = count;
            while lo < hi {
                let mid = lo + (hi - lo) / 2;
                if key(&all[mid * width..][..width]) < begin {
                    lo = mid + 1;
                } else {
                    hi = mid;
                }
            }
            let index = lo;
            if all.get(index * width..(index + 1) * width) != Some(record)
                || all.get((index + 1) * width..(index + 2) * width).is_some_and(|r| key(r) == begin)
            {
                return None;
            }
            chunks.push((i * width, out.file_off as usize + index * width, width));
        }
        c.sections[si].chunks = chunks;
    }
    let (proof, sections) = shape(o, &c, None).ok()?;
    c.proof = proof;
    for (section, proof) in c.sections.iter_mut().zip(sections) {
        section.proof = proof;
    }
    Some(c)
}
fn encode(c: &Context, state: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    c.encode(state, &mut out);
    out
}
impl Context {
    /// How much `encode` writes.
    pub fn encoded_len(&self, state: &[u8]) -> usize {
        let outputs: usize = self.outputs.iter().map(|s| 72 + s.name.len()).sum();
        let section = |s: &Section| 112 + s.chunks.len() * 24 + s.relocs.len() * 56 + s.protected.len() * 16;
        let sections: usize = self.sections.iter().map(section).sum();
        let symbols = self.locals.len() * 24 + self.publics.len() * 8;
        88 + state.len() + self.source_path.len() + outputs + symbols + sections
    }
    pub fn encode(&self, state: &[u8], out: &mut Vec<u8>) {
        let len = self.encoded_len(state);
        out.reserve(len);
        let end = out.len() + len;
        out.extend_from_slice(b"PDBGCTXT");
        out.extend_from_slice(&self.proof);
        put(out, self.image_base as usize);
        blob(out, state);
        blob(out, self.source_path.as_bytes());
        put(out, self.outputs.len());
        for s in &self.outputs {
            blob(out, &s.name);
            for v in [
                s.chars as usize,
                s.align as usize,
                s.size as usize,
                s.rva as usize,
                s.file_off as usize,
                usize::from(s.has_raw),
                s.initialized_size.map_or(usize::MAX, |size| size as usize),
                usize::from(s.number()),
            ] {
                put(out, v);
            }
        }
        put(out, self.locals.len());
        for (&local, def) in self.locals.iter().zip(&self.defs) {
            put(out, local as usize);
            put(out, def.map_or(usize::MAX, |d| d.0 as usize));
            put(out, def.map_or(usize::MAX, |d| d.1.index()));
        }
        put(out, self.publics.len());
        for &i in &self.publics {
            put(out, i);
        }
        put(out, usize::from(self.code_publics));
        put(out, self.sections.len());
        for s in &self.sections {
            for n in [
                s.placement.out.index(),
                s.placement.off as usize,
                usize::from(s.placement.dropped()),
                usize::from(s.placement.folded) | usize::from(s.placement.local_only) << 1,
                s.len,
                s.capacity,
                usize::from(s.editable),
                usize::from(s.debug),
                s.fill as usize,
                s.chunks.len(),
            ] {
                put(out, n);
            }
            for &(a, b, n) in &s.chunks {
                put(out, a);
                put(out, b);
                put(out, n);
            }
            put(out, s.relocs.len());
            for r in &s.relocs {
                for n in [
                    r.symbol,
                    usize::from(r.call),
                    r.kind as usize,
                    usize::from(r.absolute),
                    r.rva as usize,
                    r.place.offset().map_or(usize::MAX, |n| n as usize),
                    r.place.number().map_or(usize::MAX, usize::from),
                ] {
                    put(out, n);
                }
            }
            put(out, s.protected.len());
            for &(a, b) in &s.protected {
                put(out, a);
                put(out, b);
            }
            out.extend_from_slice(&s.proof);
        }
        debug_assert_eq!(out.len(), end);
    }
}
// Keep the type state borrowed until a change needs to outlive the snapshot.
fn decode(bytes: &[u8]) -> Option<(Context, &[u8])> {
    let mut c = Cursor::new(bytes);
    if &c.array::<8>()? != b"PDBGCTXT" {
        return None;
    }
    let proof = c.array::<16>()?;
    let image_base = c.num()? as u64;
    let state = c.blob()?;
    let source_path = c.string()?;
    let n = c.count::<64>()?;
    let mut outputs = Vec::with_capacity(n);
    for _ in 0..n {
        let name = c.blob()?.to_vec();
        let chars = u32::try_from(c.num()?).ok()?;
        let align = c.num()? as u64;
        let size = c.num()? as u64;
        let rva = c.num()? as u64;
        let file_off = c.num()? as u64;
        let has_raw = c.flag()?;
        let initialized_size = match c.num()? {
            usize::MAX => None,
            n => Some(n as u64),
        };
        let number = std::num::NonZeroU16::new(u16::try_from(c.num()?).ok()?);
        outputs.push(OutSec { number, name, chars, align, size, rva, file_off, has_raw, initialized_size });
    }
    let n = c.count::<24>()?;
    let mut locals = Vec::with_capacity(n);
    let mut defs = Vec::with_capacity(n);
    for _ in 0..n {
        locals.push(c.num()? as u64);
        let rva = c.num()?;
        let out = c.num()?;
        defs.push(if rva == usize::MAX && out == usize::MAX {
            None
        } else {
            if out >= outputs.len()
                && ![bald_pe_debug_relocations::HEADER_OUT as usize, bald_pe_debug_relocations::ABSOLUTE_OUT as usize]
                    .contains(&out)
            {
                return None;
            }
            Some((rva as u64, OutputSectionId::from_u32(u32::try_from(out).ok()?)))
        });
    }
    let publics = c.list::<8, _>(|c| {
        let i = c.num()?;
        (i < locals.len()).then_some(i)
    })?;
    let code_publics = c.flag()?;
    let sections = c.list::<96, _>(|c| {
        let out = c.num()?;
        if out >= outputs.len() {
            return None;
        }
        let off = c.num()? as u64;
        let dropped = c.flag()?;
        let flags = c.num()?;
        if flags > 3 {
            return None;
        }
        let placement = Placement {
            out: OutputSectionId::from_u32(u32::try_from(out).ok()?),
            off,
            disposition: if dropped { bald_pe_write_plan::Disposition::Discarded } else { Default::default() },
            folded: flags & 1 != 0,
            local_only: flags & 2 != 0,
            script_sequence: 0,
        };
        let len = c.num()?;
        let capacity = c.num()?;
        if len > capacity {
            return None;
        }
        let editable = c.flag()?;
        let debug = c.flag()?;
        let fill = u32::try_from(c.num()?).ok()?;
        if !matches!(fill, 0 | 0xcccccccc | 0xd4200020) {
            return None;
        }
        let chunks = c.list::<24, _>(|c| Some((c.num()?, c.num()?, c.num()?)))?;
        let relocs = c.list::<56, _>(|c| {
            let symbol = c.num()?;
            if symbol >= locals.len() {
                return None;
            }
            let call = c.flag()?;
            let kind = u16::try_from(c.num()?).ok()?;
            let absolute = c.flag()?;
            let rva = c.num()? as u64;
            let offset = c.num()?;
            let number = c.num()?;
            Some(Reloc { call, symbol, kind, absolute, rva, place: Place::read(kind, absolute, offset, number)? })
        })?;
        let protected = c.ranges(len)?;
        let proof = c.array::<16>()?;
        Some(Section { placement, len, capacity, editable, debug, fill, chunks, relocs, protected, proof })
    })?;
    if !c.is_done() {
        return None;
    }
    let context = Context { sections, outputs, locals, defs, publics, code_publics, image_base, source_path, proof };
    Some((context, state))
}
pub struct Change {
    pub object: Vec<u8>,
    pub name: String,
    context: Context,
    state: Vec<u8>,
    sizes: Vec<bald_pdb_model::Resize>,
    data_crcs: Vec<bald_pdb_model::UpdateCrc>,
    module: usize,
}
pub struct Patch {
    pub writes: Vec<(usize, Vec<u8>)>,
    pub encoded: Vec<u8>,
    pub change: Change,
}
/// Plan a patch of one changed object, or say why it must link in full.
pub fn prepare(
    module: usize,
    o: &CoffObject<'_>,
    encoded: &[u8],
    image: &[u8],
    entry_at: &impl Fn() -> Option<usize>,
) -> Result<Patch, String> {
    const RANGE: &str = "a recorded contribution is out of range";
    let (mut context, state) = decode(encoded).ok_or("it has no recorded patch state")?;
    let mut known = Bindings::default();
    for (si, section) in context.sections.iter().enumerate() {
        for (ri, r) in section.relocs.iter().enumerate() {
            known.entry((r.symbol, r.kind)).or_insert((si, ri));
        }
    }
    let (head, sections) = shape(o, &context, Some(&known))?;
    if let Some(si) = (0..sections.len()).find(|&si| sections[si] != context.sections[si].proof) {
        let s = &context.sections[si];
        let what = if s.editable {
            "relocation targets or protected bytes"
        } else if s.debug {
            "header"
        } else {
            "bytes or relocations"
        };
        return Err(format!(
            "section {} ({}) changed its {what}",
            si + 1,
            String::from_utf8_lossy(o.section_name_at(si))
        ));
    }
    if head != context.proof {
        return Err("its header or symbols changed".into());
    }
    let mut writes = Vec::new();
    let mut sizes = Vec::new();
    let mut data_crcs = Vec::new();
    for si in 0..o.sections.len() {
        let s = &context.sections[si];
        if !s.editable {
            continue;
        }
        let mut bytes = apply(o, si, &context, Some(&known)).ok_or("a relocation has no recorded binding")?;
        let len = bytes.len();
        let output = &context.outputs[s.placement.out.index()];
        let offset = usize::try_from(output.file_off + s.placement.off).map_err(|_| RANGE)?;
        if removes_entry(offset, s.len, len, entry_at) {
            return Err("the entry symbol is outside its defining section".into());
        }
        bytes.resize(s.capacity, 0);
        for (i, byte) in bytes.iter_mut().enumerate().skip(len) {
            *byte = s.fill.to_le_bytes()
                [((context.outputs[s.placement.out.index()].file_off + s.placement.off) as usize + i) % 4];
        }
        for &(input, output, length) in &s.chunks {
            let before = output.checked_add(length).and_then(|end| image.get(output..end)).ok_or(RANGE)?;
            let replacement = input.checked_add(length).and_then(|end| bytes.get(input..end)).ok_or(RANGE)?;
            if is(o.section_name_at(si), b".pdata") && before.get(..4) != replacement.get(..4) {
                return Err("an unwind record's function moved".into());
            }
            if before != replacement {
                writes.push((output, replacement.to_vec()));
            }
        }
        if s.len != len {
            sizes.push(bald_pdb_model::Resize {
                at: bald_pdb_model::ContributionAt {
                    section: context.outputs[s.placement.out.index()].number(),
                    offset: u32::try_from(s.placement.off).map_err(|_| RANGE)?,
                },
                old: u32::try_from(s.len).map_err(|_| RANGE)?,
                new: u32::try_from(len).map_err(|_| RANGE)?,
            });
        }
        // Its contribution keeps its bytes' CRC.
        let (number, header) = (context.outputs[s.placement.out.index()].number(), &o.sections[si]);
        if number != 0 {
            data_crcs.push(bald_pdb_model::UpdateCrc {
                at: bald_pdb_model::ContributionAt {
                    section: number,
                    offset: u32::try_from(s.placement.off).map_err(|_| RANGE)?,
                },
                size: u32::try_from(len).map_err(|_| RANGE)?,
                crc: bald_pdb_model::data_crc(o.data, header.pointer_to_raw_data, header.size_of_raw_data),
            });
        }
        context.sections[si].len = len;
    }
    let next = if state.is_empty() {
        Vec::new()
    } else {
        let types = o.codeview_types().map_err(|error| error.to_string())?;
        bald_pdb_incremental_state::state::advance_state(state, types)
            .ok_or("its type records changed beyond the recorded proof")?
    };
    let encoded = encode(&context, &next);
    Ok(Patch {
        writes,
        encoded,
        change: Change {
            object: o.data.to_vec(),
            name: o.name.clone(),
            context,
            state: state.to_vec(),
            sizes,
            data_crcs,
            module,
        },
    })
}

/// A fixed-layout patch can shorten a contribution while keeping its public
/// symbols' addresses. The image's entry must still name an emitted byte.
pub fn removes_entry(start: usize, old_len: usize, new_len: usize, entry_at: &impl Fn() -> Option<usize>) -> bool {
    new_len < old_len
        && entry_at().and_then(|at| at.checked_sub(start)).is_some_and(|offset| (new_len..old_len).contains(&offset))
}
impl Change {
    pub fn has_pdb(&self) -> bool {
        !self.state.is_empty()
    }
    pub fn module<'a>(&'a self, par: &bald_par::Par, objects: &'a [CoffObject<'a>]) -> Option<incremental::Change<'a>> {
        let o = &objects[0];
        let c = &self.context;
        let defs: Vec<_> = c
            .defs
            .iter()
            .enumerate()
            .filter_map(|(i, d)| {
                d.filter(|(_, out)| out.index() < c.outputs.len())
                    .map(|(rva, out)| (o.symbol_name(&o.symbols.at(i)), Def::synthetic(rva, out)))
            })
            .collect();
        let defs = bald_pe_names::names::NameMap::from_groups(par, &[defs], |_, _| {});
        let mut modules = bald_pe_write_debug::collect_pdb_modules_with_metadata(
            par,
            objects,
            &[c.sections.iter().map(|s| s.placement).collect()],
            &defs,
            &bald_pe_local_rvas::LocalRvas::listed(vec![c.locals.clone()]),
            &c.outputs,
            bald_pe_write_debug::ModuleMetadata {
                collected: None,
                source_names: None,
                record_patches: false,
                relocation_target: &|_, reloc| {
                    c.defs.get(reloc.symbol.index())?.map(|(rva, out)| bald_pe_debug_relocations::retained(rva, out))
                },
                image_base: c.image_base,
                patch_inputs: None,
                comdats: None,
                public_sources: Some(std::slice::from_ref(&c.publics)),
                code_publics: c.code_publics,
            },
        )
        .ok()?;
        let mut input = modules.pop().filter(|module| module.warnings.is_empty())?; // Only a full link warns.
        let base = (!c.source_path.is_empty()).then_some(c.source_path.as_str());
        bald_pe_write_types::absolute_sources(&mut input, base);
        Some(incremental::Change {
            module: self.module,
            input,
            state: &self.state,
            sizes: self.sizes.clone(),
            data_crcs: self.data_crcs.clone(),
            contributions: None,
            publics: Vec::new(),
            retired: None,
        })
    }
}

pub fn with_state(encoded: &[u8], state: Vec<u8>) -> Option<Vec<u8>> {
    let (context, _) = decode(encoded)?;
    Some(encode(&context, &state))
}

pub fn retire_type_ownership(encoded: &[u8]) -> Option<Vec<u8>> {
    if encoded.is_empty() {
        return Some(Vec::new());
    }
    let (context, state) = decode(encoded)?;
    if state.is_empty() {
        return Some(encoded.to_vec());
    }
    let next = bald_pdb_incremental_state::state::retire_ownership(state)?;
    Some(encode(&context, &next))
}

pub fn reindex_types(encoded: &[u8], repair: &incremental::reindex::Reindex) -> Option<Vec<u8>> {
    let (context, state) = decode(encoded)?;
    if state.is_empty() {
        return Some(encoded.to_vec());
    }
    let next = incremental::reindex::rewrite_state(state, repair)?;
    Some(encode(&context, &next))
}

#[test]
fn cached_relocation_place_rejects_unrecordable_combinations() {
    let absent = usize::MAX;
    assert_eq!(Place::read(3, false, 11, 2), Some(Place::Section { offset: 11, number: 2 }));
    assert_eq!(Place::read(3, true, absent, absent), Some(Place::None));
    assert_eq!(Place::read(3, false, 11, absent), None);
    assert_eq!(Place::read(3, false, absent, 1), None);
    assert_eq!(Place::read(3, true, 0, 1), None);
    for kind in [10, 13] {
        assert_eq!(Place::read(kind, true, absent, 7), Some(Place::NumberOnly(7)));
        assert_eq!(Place::read(kind, false, absent, 0), Some(Place::NumberOnly(0)));
        assert_eq!(Place::read(kind, false, 1, 7), Some(Place::Section { offset: 1, number: 7 }));
        assert_eq!(Place::read(kind, false, absent, absent), None);
    }
}

#[test]
fn local_bindings_match_first_symbol_and_kind_even_after_reordering() {
    for len in [0, 1, 17, 48, 49, 2048] {
        let rows: Vec<_> = (0..len)
            .map(|i| Reloc {
                symbol: i % 73,
                kind: (i % 3) as u16,
                call: false,
                absolute: false,
                rva: i as u64,
                place: Place::None,
            })
            .collect();
        let mut lookup = local_bindings(&rows);
        for _ in 0..len {
            assert_eq!(lookup((0, 0)).unwrap().rva, 0);
        }
        for symbol in (0..75).rev() {
            for kind in 0..4 {
                let first = rows.iter().find(|r| r.symbol == symbol && r.kind == kind);
                assert_eq!(lookup((symbol, kind)).map(|r| r.rva), first.map(|r| r.rva));
            }
        }
    }
}
