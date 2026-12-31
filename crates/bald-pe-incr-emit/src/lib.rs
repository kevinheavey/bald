use bald_coff::CoffObject;
use bald_coff_types::SymbolId;
use bald_coff_types::{IMAGE_REL_AMD64_SECREL, IMAGE_REL_AMD64_SECTION, IMAGE_SYM_ABSOLUTE};
use rustc_hash::{FxHashMap, FxHashSet};

/// Relocations to a section number or section offset: they need the
/// target's output section.
fn section_relative(arm64: bool, rtype: u16) -> bool {
    if arm64 {
        // SECREL, SECREL_LOW12A, SECREL_HIGH12A, SECREL_LOW12L, SECTION.
        matches!(rtype, 0x8..=0xb | 0xd)
    } else {
        matches!(rtype, IMAGE_REL_AMD64_SECTION | IMAGE_REL_AMD64_SECREL)
    }
}
use bald_pe_incr_model::Resolved;
use bald_pe_incr_place::place::{FileBacked, Layout};
use bald_pe_incr_state::state::State;
use bald_pe_output_field::thunk;
use bald_pe_reloc_field::RelocInput;
use bald_pe_write_plan::NO_RVA;
use bald_pe_write_reloc::apply_reloc_with_weak;

/// What a re-placed object adds to the image's tables.
#[derive(Default)]
pub struct Emitted {
    /// Base relocation sites of the placed sections.
    pub bases: Vec<(u64, u16)>,
    /// Its relocated `.pdata` records.
    pub pdata: Vec<u8>,
    pub code: bald_pe_incr_refs::CodeReferences,
    pub private_data: bool,
}

/// The file offset of `rva` in the recorded output sections.
fn file_offset(state: &State, rva: u64) -> Option<usize> {
    state
        .outputs
        .iter()
        .find_map(|o| (rva >= o.rva && rva < o.rva + o.size).then(|| (o.file_off + rva - o.rva) as usize))
}

use bald_pe_write_types::{OutputSectionId, RelocTarget as Target};

/// A pinned entry may differ from its relocated body. Never recover a
/// direct entry by comparing addresses belonging to different symbols.
#[derive(Clone, Copy)]
struct SymbolRvas<'a> {
    layout: &'a Layout,
    symbol: SymbolId,
}
impl<'a> SymbolRvas<'a> {
    #[inline]
    fn at(layout: &'a Layout, symbol: SymbolId) -> Self {
        Self { layout, symbol }
    }
    // Most relocations need only one column. Keep its lookup lazy.
    #[inline]
    fn body(self) -> u64 {
        self.layout.actual[self.symbol.index()]
    }
    #[inline]
    fn public(self) -> u64 {
        self.layout.public[self.symbol.index()]
    }
    #[inline]
    fn direct(self) -> bool {
        let body = self.body();
        body != NO_RVA && body == self.public()
    }
}

/// The entries of the patch's functions that every relocation of an object may ask for.
struct Entries<'a> {
    layouts: &'a [Layout],
    /// Those that the patch leaves without a jump, once one is asked for.
    direct: std::cell::OnceCell<FxHashSet<u64>>,
    /// The first public address of each function that the object's jumps lead to.
    moved: FxHashMap<u64, u64>,
}

impl<'a> Entries<'a> {
    fn new(layout: &Layout, layouts: &'a [Layout]) -> Self {
        let moved = layout.thunks.iter().rev().map(|&(public, body)| (body, public)).collect();
        Self { layouts, direct: Default::default(), moved }
    }

    fn direct(&self, rva: u64) -> bool {
        let direct = self.direct.get_or_init(|| {
            let addresses = self.layouts.iter().flat_map(|layout| layout.actual.iter().zip(&layout.public));
            let kept = addresses.filter(|(body, public)| body == public && **body != NO_RVA);
            kept.map(|(&body, _)| body).collect()
        });
        direct.contains(&rva)
    }
}

fn resolve(
    state: &State,
    object: &CoffObject<'_>,
    layout: &Layout,
    id: SymbolId,
    unwind: bool,
) -> Result<Target, String> {
    let symbol = object
        .symbols
        .get(id.index())
        .ok_or_else(|| format!("{}: a relocation names a missing symbol", object.name))?;
    if symbol.section_number > 0 {
        let symbol_rvas = SymbolRvas::at(layout, id);
        let rva = if unwind { symbol_rvas.body() } else { symbol_rvas.public() };
        if rva != NO_RVA {
            let si = symbol.section_number as usize - 1;
            let out = layout.outs.get(si).copied().flatten();
            return Ok(Target::image(rva, out.map(OutputSectionId::from_u32)));
        }
        if symbol.storage_class != bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL {
            return Err(format!("{}: a relocation refers to a section this link leaves out", object.name));
        }
    } else if symbol.section_number == IMAGE_SYM_ABSOLUTE
        && symbol.storage_class != bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL
    {
        return Ok(Target::absolute_value(u64::from(symbol.value)));
    }
    let mut name = object.symbol_name(&symbol);
    let mut fallback = object.weak_fallback_index(id);
    loop {
        match state.resolve(name) {
            Some(Resolved::Defined { rva, out }) => {
                return Ok(Target::image(rva, Some(OutputSectionId::from_u32(out))));
            }
            Some(Resolved::Absolute(value)) => {
                // GNU ld gives a missing name's null to weak references only
                // (`weak_defaults` is empty for lld-link).
                if value == 0
                    && symbol.section_number == 0
                    && symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL
                    && state.weak_default(bald_pe_incr_state::state::name_key(name))
                {
                    return Err(format!(
                        "{} refers to `{}`, which only a weak reference's default defines",
                        object.name,
                        String::from_utf8_lossy(name)
                    ));
                }
                return Ok(Target::absolute_value(value));
            }
            Some(Resolved::Address(rva)) => {
                return Ok(Target::image(rva, None));
            }
            Some(Resolved::Gone) | None => {}
        }
        // Its aliases depend on the driver: the state has those in use.
        if name == b"__ImageBase" {
            return Ok(Target::image(0, None));
        }
        match fallback.take() {
            Some(next) => {
                let next = &object.symbols.at(next.index());
                if next.section_number == IMAGE_SYM_ABSOLUTE {
                    return Ok(Target::absolute_value(u64::from(next.value)));
                }
                name = object.symbol_name(next);
            }
            None => {
                return Err(format!(
                    "{} refers to `{}`, which the image does not define",
                    object.name,
                    String::from_utf8_lossy(name)
                ));
            }
        }
    }
}

/// The target a PDB relocation sees after re-placement.
pub fn debug_target(
    state: &State,
    object: &CoffObject<'_>,
    layout: &Layout,
    symbol: SymbolId,
) -> Option<bald_pe_write_plan::RelocTarget> {
    resolve(state, object, layout, symbol, true).ok()
}

// An unchanged contribution still containing this named entry has no jump
// replacing it. Retained COMDAT bodies must still own the name's pin; an old
// provider cannot prove the new provider's canonical entry.
fn unchanged_entry(state: &State, name: &[u8], rva: u64) -> bool {
    let Some(owner) = state.owner_of(rva) else {
        return false;
    };
    if state.in_patch.contains(&owner) {
        return false;
    }
    state.objects[owner].detail.as_ref().is_none_or(|detail| {
        let key = bald_pe_incr_state::state::name_key(name);
        detail.pinned.iter().any(|pin| pin.key == key && pin.rva == rva) && state.slot_of(detail, rva).is_some()
    })
}

/// The addend of an address-forming relocation and whether it is stored
/// inline, so that a changed target keeps it. ARM64 `adr`/`adrp`/`add`
/// immediates are not: retargeting one half of a pair would split it.
fn entry_addend(machine: u16, kind: u16, bytes: &[u8], at: usize) -> Option<(u64, bool)> {
    use bald_coff_types::{
        IMAGE_FILE_MACHINE_AMD64, IMAGE_FILE_MACHINE_ARM64, IMAGE_FILE_MACHINE_I386, IMAGE_REL_AMD64_ADDR32,
        IMAGE_REL_AMD64_ADDR32NB, IMAGE_REL_AMD64_ADDR64, IMAGE_REL_AMD64_REL32, IMAGE_REL_AMD64_REL32_5,
        IMAGE_REL_ARM64_ADDR32, IMAGE_REL_ARM64_ADDR32NB, IMAGE_REL_ARM64_ADDR64, IMAGE_REL_ARM64_PAGEBASE_REL21,
        IMAGE_REL_ARM64_PAGEOFFSET_12A, IMAGE_REL_ARM64_REL21, IMAGE_REL_ARM64_REL32,
    };
    let word = || bytes.get(at..at + 4).map(|b| u32::from_le_bytes(b.try_into().unwrap()));
    let quad = || bytes.get(at..at + 8).map(|b| (u64::from_le_bytes(b.try_into().unwrap()), true));
    let inline32 = || word().map(|v| (v as i32 as u64, true));
    match (machine, kind) {
        // DIR32, DIR32NB, REL32.
        (IMAGE_FILE_MACHINE_I386, 6 | 7 | 0x14) => inline32(),
        (IMAGE_FILE_MACHINE_AMD64, IMAGE_REL_AMD64_ADDR64) | (IMAGE_FILE_MACHINE_ARM64, IMAGE_REL_ARM64_ADDR64) => {
            quad()
        }
        (IMAGE_FILE_MACHINE_AMD64, IMAGE_REL_AMD64_ADDR32 | IMAGE_REL_AMD64_ADDR32NB)
        | (IMAGE_FILE_MACHINE_AMD64, IMAGE_REL_AMD64_REL32..=IMAGE_REL_AMD64_REL32_5)
        | (IMAGE_FILE_MACHINE_ARM64, IMAGE_REL_ARM64_ADDR32 | IMAGE_REL_ARM64_ADDR32NB | IMAGE_REL_ARM64_REL32) => {
            inline32()
        }
        (IMAGE_FILE_MACHINE_ARM64, IMAGE_REL_ARM64_PAGEBASE_REL21 | IMAGE_REL_ARM64_REL21) => word().map(|v| {
            let imm = u64::from(((v >> 29) & 3) | ((v >> 3) & 0x1f_fffc));
            (((imm << 43) as i64 >> 43) as u64, false)
        }),
        (IMAGE_FILE_MACHINE_ARM64, IMAGE_REL_ARM64_PAGEOFFSET_12A) => {
            word().map(|v| (u64::from((v >> 10) & 0xfff), false))
        }
        _ => None,
    }
}

/// Whether a relocation is measured from its own field in data, which code
/// sections can hold too. Its addend then also holds the field's place (a
/// switch's `.long case - table`), so it never says which address the program
/// will form. Before the field, x86 code has the opcode of a call or jump, or
/// the ModRM byte of an operand relative to `rip`.
fn measured_from_data(machine: u16, kind: u16, code: bool, bytes: &[u8], at: usize) -> bool {
    use bald_coff_types::{
        IMAGE_FILE_MACHINE_AMD64, IMAGE_FILE_MACHINE_ARM64, IMAGE_FILE_MACHINE_I386, IMAGE_REL_AMD64_REL32,
        IMAGE_REL_AMD64_REL32_5, IMAGE_REL_ARM64_REL32, IMAGE_REL_I386_REL32,
    };
    let branch = || matches!(bytes[..at], [.., 0xe8 | 0xe9] | [.., 0x0f, 0x80..=0x8f]);
    match (machine, kind) {
        (IMAGE_FILE_MACHINE_AMD64, IMAGE_REL_AMD64_REL32..=IMAGE_REL_AMD64_REL32_5) => {
            !code || !branch() && !matches!(bytes[..at], [.., modrm] if modrm & 0xc7 == 5)
        }
        (IMAGE_FILE_MACHINE_ARM64, IMAGE_REL_ARM64_REL32) => true,
        (IMAGE_FILE_MACHINE_I386, IMAGE_REL_I386_REL32) => !code || !branch(),
        _ => false,
    }
}

/// Section `si`'s bytes with its relocations applied for address `rva`.
#[expect(clippy::too_many_arguments)]
fn relocate(
    state: &State,
    numbers: &[u16],
    object: &CoffObject<'_>,
    layout: &Layout,
    entries: &Entries<'_>,
    si: usize,
    rva: u64,
    (emitted, named): (&mut Emitted, &mut [Option<Target>]),
) -> Result<Vec<u8>, String> {
    let header = &object.sections[si];
    let mut bytes = object.section_data(header).to_vec();
    let name = object.section_name_at(si);
    let unwind = bald_pe_incr_refs::unwind(name);
    let code = header.characteristics & bald_coff_types::IMAGE_SCN_CNT_CODE != 0;
    for r in object.relocs(si) {
        // A name another object defines is looked up once per object, not
        // once per relocation: a call site each.
        let index = r.symbol.index();
        let mut target = match named.get(index).copied().flatten() {
            Some(target) => target,
            None => {
                let target = resolve(state, object, layout, r.symbol, unwind)?;
                if object.symbols.at(index).section_number <= 0
                    && let Some(slot) = named.get_mut(index)
                {
                    *slot = Some(target);
                }
                target
            }
        };
        // GNU as names the section for same-object function addresses
        // (`.quad f`, `lea f(%rip)`, `.long f`). Preserve the public entry
        // even when its body moved behind a thunk, as a symbol reference
        // does: function pointers must still compare equal.
        if !layout.thunks.is_empty()
            && !unwind
            && object.symbols.at(index).storage_class != bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL
            && let Some((addend, inline)) = entry_addend(state.machine, r.rtype, &bytes, r.virtual_address as usize)
            && !measured_from_data(state.machine, r.rtype, code, &bytes, r.virtual_address as usize)
        {
            let address = target.rva.wrapping_add(addend);
            if let Some(public) = entries.moved.get(&address) {
                if !inline {
                    return Err(format!(
                        "{} forms a moved function's address in code, requiring a full link",
                        object.name
                    ));
                }
                target.rva = public.wrapping_sub(addend);
            }
        }
        if bald_pe_incr_refs::is_address(state.machine, r.rtype) {
            let symbol_rvas = SymbolRvas::at(layout, r.symbol);
            let own = symbol_rvas.body() != NO_RVA;
            let private = object.symbols.at(index).storage_class != bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL;
            if own && private && !unwind && layout.shared[si] {
                if target
                    .out()
                    .is_some_and(|out| state.outputs[out.index()].chars & bald_coff_types::IMAGE_SCN_CNT_CODE != 0)
                {
                    if state.code.retained.binary_search(&target.rva).is_err() {
                        emitted.code.retained.push(target.rva);
                    }
                } else {
                    emitted.private_data = true;
                }
            } else if target
                .out()
                .is_some_and(|out| state.outputs[out.index()].chars & bald_coff_types::IMAGE_SCN_CNT_CODE != 0)
                && !(own && (unwind || private))
                && bald_pe_incr_refs::has_addend(state.machine, r, &bytes)
                && state.code.entry.binary_search(&target.rva).is_err()
            {
                let direct = symbol_rvas.direct()
                    || state.machine == bald_coff_types::IMAGE_FILE_MACHINE_I386
                        && (entries.direct(target.rva)
                            || unchanged_entry(state, object.symbol_name(&object.symbols.at(index)), target.rva));
                if direct {
                    emitted.code.entry.push(target.rva);
                } else {
                    return Err(format!("{} has a displaced code reference requiring a full link", object.name));
                }
            }
        }
        let out = target.out().map(OutputSectionId::get).or_else(|| {
            (!target.absolute() && section_relative(state.arm64(), r.rtype))
                .then(|| {
                    state
                        .outputs
                        .iter()
                        .enumerate()
                        .find(|(_, o)| o.rva <= target.rva && target.rva - o.rva < o.size)
                        .map(|(i, _)| i as u32)
                })
                .flatten()
        });
        // MSVC's SECTION sentinel for absolute and synthetic header symbols
        // counts the image's sections, `.reloc` included, which this patch
        // may change for objects it leaves alone: a full link writes it, and
        // records no re-placing state for an image with one.
        if out.is_none() && matches!(r.rtype, 10 | 13) {
            return Err(format!(
                "{} has a SECTION relocation to an absolute symbol, requiring a full link",
                object.name
            ));
        }
        let number = out.and_then(|out| numbers.get(out as usize).copied()).filter(|&n| n != 0);
        if section_relative(state.arm64(), r.rtype) && number.is_none() {
            return Err(format!("{} has a section-relative relocation to a symbol outside any section", object.name));
        }
        let section_offset =
            out.and_then(|out| state.outputs.get(out as usize)).map(|o| target.rva.wrapping_sub(o.rva));
        apply_reloc_with_weak(
            &mut bytes,
            &RelocInput {
                target_absolute: target.absolute(),
                machine: state.machine,
                field: r.virtual_address as usize,
                rtype: r.rtype,
                target_rva: target.rva,
                target_section_offset: section_offset,
                target_section_number: number,
                site_rva: rva + u64::from(r.virtual_address),
                image_base: state.image_base,
            },
            &mut emitted.bases,
            || {
                header.characteristics & bald_coff_types::IMAGE_SCN_CNT_CODE != 0
                    && object
                        .weak_fallback_index(r.symbol)
                        .and_then(|index| object.symbols.get(index.index()))
                        .is_some_and(|fallback| fallback.section_number == IMAGE_SYM_ABSOLUTE && fallback.value == 0)
            },
        )
        .map_err(|e| format!("{}: {e}", object.name))?;
    }
    Ok(bytes)
}

/// The file-owned intersection of a virtual section range.
fn backed(
    output: &bald_pe_incr_model::OutputState,
    headers: &bald_pe_incr_tables::headers::Headers,
    offset: u64,
    len: u64,
) -> Result<(usize, usize), String> {
    let (_, header) = headers.section_at(output.rva).ok_or("zero fill has no output header")?;
    if output.file_off != u64::from(header.raw_offset) {
        return Err("zero fill has foreign file backing".into());
    }
    let len = len.min(u64::from(header.raw_size).saturating_sub(offset));
    let at = output
        .file_off
        .checked_add(offset.min(u64::from(header.raw_size)))
        .and_then(|n| usize::try_from(n).ok())
        .ok_or("zero fill file coordinate overflows")?;
    Ok((at, usize::try_from(len).map_err(|_| "zero fill length exceeds usize")?))
}

/// Fill the slots the re-placed object freed: traps in code, zeros in data.
pub fn clear(
    state: &State,
    layout: &Layout,
    headers: &bald_pe_incr_tables::headers::Headers,
    image: &mut bald_pe_incr_image::image::Image<'_>,
) -> Result<(), String> {
    for &(out, off, capacity, code) in &layout.freed {
        let o = &state.outputs[out as usize];
        if o.file_off != 0 && o.chars & bald_coff_types::IMAGE_SCN_CNT_UNINITIALIZED_DATA == 0 && capacity > 0 {
            let (at, capacity) = if o.size > o.reserve.1 {
                backed(o, headers, off, capacity)?
            } else {
                ((o.file_off + off) as usize, capacity as usize)
            };
            if code && state.arm64() {
                image.fill_word(at, capacity, 0xd420_0020u32.to_le_bytes())?;
            } else {
                image.fill(at, capacity, if code { state.trap() } else { 0 })?;
            }
        }
    }
    Ok(())
}

/// Write the re-placed object into `image`, after every object's `clear`,
/// and return what it adds to the image's tables.
pub fn emit(
    state: &State,
    (numbers, headers): (&[u16], &bald_pe_incr_tables::headers::Headers),
    object: &CoffObject<'_>,
    layout: &Layout,
    layouts: &[Layout],
    image: &mut bald_pe_incr_image::image::Image<'_>,
) -> Result<Emitted, String> {
    // A full link refuses an undefined external even when no relocation
    // uses it (`_fltused`): leave its diagnostic to one. Relocating resolves
    // the names relocations use, so only the rest are looked up here.
    let mut relocated = vec![false; object.symbols.len()];
    for si in layout.placed.iter().map(|p| p.section).chain(layout.pdata.iter().copied()) {
        for r in object.relocs(si) {
            if let Some(seen) = relocated.get_mut(r.symbol.index()) {
                *seen = true;
            }
        }
    }
    for (index, symbol) in object.symbols.iter().enumerate() {
        if !relocated[index]
            && symbol.section_number == 0
            && symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL
            && symbol.value == 0
        {
            resolve(state, object, layout, SymbolId::from_usize_unchecked(index), false)?;
        }
    }
    let mut emitted = Emitted::default();
    let entries = Entries::new(layout, layouts);
    let mut named = vec![None; object.symbols.len()];
    for p in &layout.placed {
        let o = &state.outputs[p.out as usize];
        let Some(file) = p.file_backed() else {
            if o.file_off != 0 {
                let size =
                    u64::from(object.sections[p.section].size_of_raw_data.max(object.sections[p.section].virtual_size));
                let (at, len) = backed(o, headers, p.off, size)?;
                if len != 0 {
                    image.fill(at, len, 0)?;
                }
            }
            continue;
        };
        let bytes =
            relocate(state, numbers, object, layout, &entries, p.section, o.rva + p.off, (&mut emitted, &mut named))?;
        write_initialized(image, file, o, bytes, state.arm64())?;
    }
    for &si in &layout.pdata {
        let bases = emitted.bases.len();
        let bytes = relocate(state, numbers, object, layout, &entries, si, 0, (&mut emitted, &mut named))?;
        // Its final RVA follows sorting; discard placeholder base-relocation sites.
        emitted.bases.truncate(bases);
        emitted.pdata.extend(bytes);
    }
    Ok(emitted)
}

/// Write the layout's jumps at moved functions' old addresses. Run after
/// every object is emitted: a name another object gave up has its jump in
/// that object's freed space, which its emission fills with traps.
pub fn jumps(state: &State, layout: &Layout, image: &mut bald_pe_incr_image::image::Image<'_>) -> Result<(), String> {
    for &(old, new) in &layout.thunks {
        let at = file_offset(state, old).ok_or("a jump's address is outside the image")?;
        let (bytes, len) = thunk::jump(state.arm64(), old, new).map_err(|_| "a jump is out of range")?;
        image.write(at, &bytes[..len])?;
    }
    Ok(())
}

/// Keep retained slot tails identical to the full image's instruction fill.
fn write_initialized(
    image: &mut bald_pe_incr_image::image::Image<'_>,
    file: FileBacked<'_>,
    output: &bald_pe_incr_model::OutputState,
    mut bytes: Vec<u8>,
    arm64: bool,
) -> Result<(), String> {
    let (capacity, off, code) = file.padding(output.raw);
    pad(&mut bytes, capacity, off, code, arm64);
    image.write((output.file_off + off) as usize, &bytes)
}

fn pad(bytes: &mut Vec<u8>, capacity: usize, offset: u64, code: bool, arm64: bool) {
    if code && arm64 {
        bytes.truncate(capacity);
        let trap = 0xd420_0020u32.to_le_bytes();
        bytes.extend((bytes.len()..capacity).map(|i| trap[((offset as usize) + i) & 3]));
    } else {
        bytes.resize(capacity, if code { 0xcc } else { 0 });
    }
}

#[cfg(test)]
mod padding_tests {
    use super::pad;
    #[test]
    fn retained_padding_matches_full_instruction_words() {
        for offset in 0..4 {
            let mut bytes = vec![0x42; 5];
            pad(&mut bytes, 17, offset, true, true);
            assert_eq!(&bytes[..5], &[0x42; 5]);
            let trap = 0xd420_0020u32.to_le_bytes();
            for (i, &byte) in bytes.iter().enumerate().skip(5) {
                assert_eq!(byte, trap[(offset as usize + i) & 3]);
            }
        }
        for (code, arm64, expected) in [(true, false, 0xcc), (false, true, 0), (false, false, 0)] {
            let mut bytes = vec![0x42; 5];
            pad(&mut bytes, 17, 0, code, arm64);
            assert_eq!(&bytes[5..], &[expected; 12]);
        }
    }
}

#[test]
fn direct_entry_requires_a_real_undisplaced_body() {
    let mut layout = Layout {
        features: 0,
        placed: vec![],
        shared: vec![],
        pdata: vec![],
        outs: vec![],
        actual: vec![12, 18, NO_RVA, 19],
        public: vec![12, 19, NO_RVA, 18],
        thunks: vec![],
        freed: vec![],
        old_ranges: vec![],
        detail: bald_pe_incr_model::ObjectDetail { sections: vec![], pinned: vec![], pdb_state: vec![] },
        new_names: vec![],
        gone_names: vec![],
        comdats: (0, 0),
    };
    assert!(SymbolRvas::at(&layout, SymbolId::from_u32(0)).direct());
    assert!(!SymbolRvas::at(&layout, SymbolId::from_u32(1)).direct());
    assert!(!SymbolRvas::at(&layout, SymbolId::from_u32(2)).direct());
    let direct = |rva| Entries::new(&layout, std::slice::from_ref(&layout)).direct(rva);
    assert_eq!([12, 18, 19, NO_RVA].map(direct), [true, false, false, false]);
    layout.public.clear();
    assert_eq!(SymbolRvas::at(&layout, SymbolId::from_u32(1)).body(), 18);
    assert!(!SymbolRvas::at(&layout, SymbolId::from_u32(2)).direct());
    layout.actual.clear();
    layout.public.push(12);
    assert_eq!(SymbolRvas::at(&layout, SymbolId::from_u32(0)).public(), 12);
}
#[test]
fn named_target_cache_preserves_target_kinds() {
    let section = OutputSectionId::from_u32(3);
    let absolute = Target::absolute_value(12);
    assert!(absolute.absolute());
    assert!(absolute.out().is_none());
    assert!(!Target::image(12, None).absolute());
    assert_eq!(Target::image(12, Some(section)).out(), Some(section));
    assert_eq!(size_of::<Option<Target>>(), 16);
}
