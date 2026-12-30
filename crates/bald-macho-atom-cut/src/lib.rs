//! Cuts the sections of a Mach-O object into pieces that a link can keep,
//! drop and place one by one.

use bald_macho_atom_pieces::{find_piece, find_piece_near};
use bald_macho_ids::InputSectionId;
use bald_macho_input::{MachoObject, MachoSection, SectionExtras};
use bald_macho_types::{
    CPU_TYPE_X86_64, Nlist64, RelocationInfo, S_4BYTE_LITERALS, S_8BYTE_LITERALS, S_16BYTE_LITERALS,
    X86_64_RELOC_BRANCH, X86_64_RELOC_SIGNED, X86_64_RELOC_SIGNED_1, X86_64_RELOC_SIGNED_2, X86_64_RELOC_SIGNED_4,
    X86_64_RELOC_SUBTRACTOR,
};

/// Where a piece starts and ends in its old section, and its number among
/// the new sections.
type Piece = (u64, u64, usize);

/// The size of each literal of a section of numbers.
pub fn number_size(sect_type: u32) -> Option<u64> {
    match sect_type {
        S_4BYTE_LITERALS => Some(4),
        S_8BYTE_LITERALS => Some(8),
        S_16BYTE_LITERALS => Some(16),
        _ => None,
    }
}

/// Whether `section` holds whole numbers and nothing else.
pub fn holds_numbers(section: &MachoSection) -> bool {
    number_size(section.sect_type()).is_some_and(|size| section.size.is_multiple_of(size)) && section.relocs.is_empty()
}

/// Cut `old`, the sections of `obj`, at the offsets in `cuts`. A section that
/// a relocation names is not cut unless the relocation says which piece it
/// means.
pub fn cut(obj: &mut MachoObject<'_>, mut old: Vec<MachoSection>, keep_whole: &[bool], mut cuts: Vec<Vec<u64>>) {
    // With no cuts, every section and symbol keeps its original index.
    if cuts.iter().all(|cuts| cuts.is_empty()) {
        obj.sections = old;
        return;
    }
    let names_section = protect(obj.cputype, obj.data, &old, &mut cuts);
    if cuts.iter().all(|cuts| cuts.is_empty()) {
        obj.sections = old;
        return;
    }
    for c in &mut cuts {
        order(c);
    }
    // Where each old section's pieces will land, computed before anything
    // moves so the relocations can be remapped while their addresses are
    // still the ones they were written against.
    // A section has 32 bits for the place of its contents.
    let numbered = if obj.data.len() <= u32::MAX as usize { number(&old, keep_whole, &cuts) } else { None };
    let Some(numbered) = numbered else {
        obj.sections = old;
        return;
    };
    let (pieces, count) = numbered;
    // Per old section, the piece that the last search found.
    let mut near = vec![0; old.len()];
    // Repoint section-based relocations at the piece they actually mean.
    for si in 0..old.len() {
        if names_section[si] {
            let mut relocs = std::mem::take(&mut old[si].relocs);
            retarget(obj.cputype, obj.data, &old, &old[si], &pieces, &mut near, &mut relocs);
            old[si].relocs = relocs;
        }
    }
    obj.sections = rebuild(old, &pieces, count);
    place_symbols(&obj.symbols, &obj.sections, &pieces, &mut near, &mut obj.sym_sect);
}

/// `*_RELOC_UNSIGNED` — 0 on both arm64 and x86-64. With length 3 this is a
/// plain 8-byte absolute whose field holds the target's in-object address,
/// which is what makes such a relocation re-targetable at an atom.
const UNSIGNED_RELOC: u8 = 0;

/// Take the cuts out of each section that a relocation names without saying
/// where in it the target is. Returns which sections have a relocation that
/// names a section: splitting changes nothing in the others, which hold most
/// code.
fn protect(cputype: i32, data: &[u8], old: &[MachoSection], cuts: &mut [Vec<u64>]) -> Vec<bool> {
    let mut names_section = vec![false; old.len()];
    for (section, names_section) in old.iter().zip(&mut names_section) {
        for (index, &relocation) in section.relocs.iter().enumerate() {
            let Some(target) = named_section(cputype, relocation) else { continue };
            *names_section = true;
            let Some(target) = target else { continue };
            if let Some(cuts) = cuts.get_mut(target)
                && !cuts.is_empty()
                && !says_where(cputype, data, section, index, relocation, old.get(target))
            {
                cuts.clear();
            }
        }
    }
    names_section
}

/// The section that a relocation names, `Some(None)` if its number is zero.
/// ADDEND entries carry a value, not a section index.
fn named_section(cputype: i32, relocation: RelocationInfo) -> Option<Option<usize>> {
    let arm64 = cputype != CPU_TYPE_X86_64;
    if relocation.is_extern() || arm64 && relocation.r_type() == bald_macho_types::ARM64_RELOC_ADDEND {
        return None;
    }
    Some(InputSectionId::from_macho_ordinal(relocation.symbolnum()).map(InputSectionId::index))
}

/// Whether the field of relocation `index` of `section`, which names the
/// section `target`, tells the address there.
fn says_where(
    cputype: i32,
    data: &[u8],
    section: &MachoSection,
    index: usize,
    relocation: RelocationInfo,
    target: Option<&MachoSection>,
) -> bool {
    // An address held in data may be the end of one number, not the
    // start of the next, which could move apart.
    if relocation.r_type() == UNSIGNED_RELOC
        && relocation.length() == 3
        && !after_half(cputype, section, index)
        && !target.is_some_and(holds_numbers)
    {
        return true;
    }
    x86_pcrel_target(cputype, data, section, relocation).is_some()
}

/// Whether the relocation before `index` changes what the field of `index`
/// means. A minuend's field holds its target's address only when the
/// subtrahend is a symbol; after a section-relative one it holds the
/// difference, which locates no piece. An ADDEND holds a part of the address.
fn after_half(cputype: i32, section: &MachoSection, index: usize) -> bool {
    let Some(before) = index.checked_sub(1).and_then(|at| section.relocs.get(at)) else { return false };
    match cputype {
        CPU_TYPE_X86_64 => before.r_type() == X86_64_RELOC_SUBTRACTOR && !before.is_extern(),
        bald_macho_types::CPU_TYPE_ARM => false,
        _ => {
            before.r_type() == bald_macho_types::ARM64_RELOC_SUBTRACTOR && !before.is_extern()
                || before.r_type() == bald_macho_types::ARM64_RELOC_ADDEND
        }
    }
}

/// How far after the start of an x86 displacement the place is that it counts
/// from.
fn past_field(r_type: u8) -> Option<i128> {
    match r_type {
        X86_64_RELOC_SIGNED | X86_64_RELOC_BRANCH => Some(4),
        X86_64_RELOC_SIGNED_1 => Some(5),
        X86_64_RELOC_SIGNED_2 => Some(6),
        X86_64_RELOC_SIGNED_4 => Some(8),
        _ => None,
    }
}

/// A section-based x86 displacement stores its target in the input object's
/// address space. The field stays unchanged when we give that target an atom.
fn x86_pcrel_target(cputype: i32, data: &[u8], source: &MachoSection, relocation: RelocationInfo) -> Option<u64> {
    if cputype != CPU_TYPE_X86_64 || !relocation.pcrel() || relocation.length() != 2 {
        return None;
    }
    let past = past_field(relocation.r_type())?;
    if relocation.r_address < 0 {
        return None;
    }
    let at = relocation.r_address as usize;
    let addend = bald_binary_read::read_i32_le(contents(data, source), at)?;
    u64::try_from(i128::from(source.addr) + at as i128 + past + i128::from(addend)).ok()
}

/// Put cuts in order, once each, with one at the start.
fn order(cuts: &mut Vec<u64>) {
    cuts.insert(0, 0);
    // Most are in order already, which costs one pass.
    cuts.sort_unstable();
    cuts.dedup();
}

/// How many pieces an object can have: a relocation has 24 bits for the number
/// of one, which counts from one.
const MOST_PIECES: usize = 0x00ff_ffff;

/// The pieces of each old section, and how many there are in all. `None` if
/// there are too many.
fn number(old: &[MachoSection], keep_whole: &[bool], cuts: &[Vec<u64>]) -> Option<(Vec<Vec<Piece>>, usize)> {
    let mut pieces: Vec<Vec<Piece>> = vec![Vec::new(); old.len()];
    let mut next = 0usize;
    for (si, sec) in old.iter().enumerate() {
        if cuts[si].len() >= MOST_PIECES - next {
            return None;
        }
        if keep_whole[si] || cuts[si].len() <= 1 || sec.addr.checked_add(sec.size).is_none() {
            pieces[si].push((0, sec.size, next));
            next += 1;
            continue;
        }
        for (k, &start) in cuts[si].iter().enumerate() {
            let end = cuts[si].get(k + 1).copied().unwrap_or(sec.size);
            if end >= start {
                pieces[si].push((start, end, next));
                next += 1;
            }
        }
    }
    Some((pieces, next))
}

/// Make the relocations `relocs` of `holder` name pieces instead of sections.
fn retarget(
    cputype: i32,
    data: &[u8],
    old: &[MachoSection],
    holder: &MachoSection,
    pieces: &[Vec<Piece>],
    near: &mut [usize],
    relocs: &mut [RelocationInfo],
) {
    for relocation in relocs {
        let Some(target) = named_piece(cputype, *relocation, pieces) else { continue };
        let piece = if let [(_, _, only)] = pieces[target][..] {
            only
        } else {
            let address = target_address(cputype, data, holder, *relocation);
            let offset = address.unwrap_or(0).saturating_sub(old[target].addr);
            piece_at(&pieces[target], offset, &mut near[target])
        };
        relocation.r_info = with_symbolnum(relocation.r_info, piece as u32 + 1);
    }
}

/// The number of the piece that holds `offset`, or of the last one.
fn piece_at(pieces: &[Piece], offset: u64, near: &mut usize) -> usize {
    find_piece_near(pieces, offset, near).or_else(|| pieces.last()).map_or(0, |&(_, _, piece)| piece)
}

/// The old section that a relocation names, if that has pieces. An ADDEND or
/// a PAIR names nothing: it keeps another number in the same field.
fn named_piece(cputype: i32, relocation: RelocationInfo, pieces: &[Vec<Piece>]) -> Option<usize> {
    if cputype == bald_macho_types::CPU_TYPE_ARM && relocation.r_type() == bald_macho_types::ARM_RELOC_PAIR {
        return None;
    }
    let target = named_section(cputype, relocation)??;
    if pieces.get(target)?.is_empty() { None } else { Some(target) }
}

/// Where a relocation of `holder` points in the object. Each section that is
/// cut has only relocations that [`says_where`] accepts: the field has the
/// address, or for x86-64 code the distance to it.
fn target_address(cputype: i32, data: &[u8], holder: &MachoSection, relocation: RelocationInfo) -> Option<u64> {
    if let Some(address) = x86_pcrel_target(cputype, data, holder, relocation) {
        return Some(address);
    }
    bald_binary_read::read_u64_le(contents(data, holder), relocation.r_address as usize)
}

/// The bytes of a section, none if it is zero-filled.
fn contents<'a>(data: &'a [u8], section: &'a MachoSection) -> &'a [u8] {
    if let Some(bytes) = section.rewritten() {
        return bytes;
    }
    if section.is_zerofill() || section.size == 0 {
        return &[];
    }
    &data[section.offset as usize..section.offset as usize + section.size as usize]
}

/// `r_info` with its 24-bit `r_symbolnum` field replaced by `value`.
fn with_symbolnum(r_info: u32, value: u32) -> u32 {
    (r_info & !0x00ff_ffff) | (value & 0x00ff_ffff)
}

/// The new sections, one for each piece.
fn rebuild(old: Vec<MachoSection>, pieces: &[Vec<Piece>], count: usize) -> Vec<MachoSection> {
    let mut new_secs: Vec<MachoSection> = Vec::with_capacity(count);
    for next in old.into_iter().enumerate() {
        let (si, sec) = next;
        if pieces[si].len() == 1 {
            new_secs.push(sec);
            continue;
        }
        for &(start, end, _) in &pieces[si] {
            new_secs.push(part(&sec, start, end));
        }
        // Route each relocation once, preserving its original order
        // within the destination atom. Paired ADDEND/SUBTRACTOR entries
        // share an address, so they stay together in the same order.
        distribute_relocations(&sec, &pieces[si], &mut new_secs);
    }
    new_secs
}

/// The part of `sec` from `start` to `end`, without relocations.
fn part(sec: &MachoSection, start: u64, end: u64) -> MachoSection {
    // Atoms preserve their section's alignment and address modulus,
    // as ld64's alignmentForAddress: code may keep aligned data at
    // an offset from its start. Strings infer their own alignment.
    let addr = sec.addr + start;
    let align =
        if addr == 0 || sec.sect_type() != 0x2 { sec.align_pow2 } else { sec.align_pow2.min(addr.trailing_zeros()) };
    // The parser clears lazy pointers, whose initial value is in the file.
    let extras = sec.rewritten().map(|bytes| {
        let rewritten = Some(bytes[start as usize..end as usize].to_vec());
        Box::new(SectionExtras { reloc_values: Vec::new(), rewritten })
    });
    MachoSection {
        extras,
        segname: sec.segname,
        sectname: sec.sectname,
        addr,
        size: end - start,
        offset: if sec.is_zerofill() { 0 } else { sec.offset + start as u32 },
        align_pow2: align,
        flags: sec.flags,
        alignment_offset: sec.alignment_offset + start,
        input_section: sec.input_section,
        relocs: Vec::new(),
    }
}

/// A relocation run carries either no side data or one value per entry.
struct RelocationRun<'a> {
    entries: &'a [RelocationInfo],
    values: Option<&'a [i32]>,
}

impl<'a> RelocationRun<'a> {
    fn new(source: &'a MachoSection) -> Self {
        let entries = &source.relocs[..];
        let values = source.reloc_values();
        let values = (!values.is_empty()).then_some(values);
        assert!(values.is_none_or(|v| v.len() == entries.len()));
        Self { entries, values }
    }

    fn take_prefix(&mut self, count: usize) -> Self {
        let (entries, rest) = self.entries.split_at(count);
        self.entries = rest;
        let values = self.values.as_mut().map(|values| {
            let (prefix, rest) = values.split_at(count);
            *values = rest;
            prefix
        });
        Self { entries, values }
    }
}

/// Populate newly created atoms, retaining relocation order and paired entries.
fn distribute_relocations(source: &MachoSection, pieces: &[Piece], sections: &mut [MachoSection]) {
    let run = RelocationRun::new(source);
    // With few relocations, searching just their targets is cheaper than
    // walking every atom. Otherwise exploit the usual descending order.
    if run.entries.len() >= pieces.len() && descending(run.entries) {
        distribute_in_runs(run, pieces, sections);
    } else {
        distribute_singly(run.entries, run.values, pieces, sections);
    }
}

fn descending(relocs: &[RelocationInfo]) -> bool {
    relocs.is_sorted_by_key(|r| !(r.r_address as u64))
}

/// How many of the first relocations, which descend, are at `place` or after.
fn from_place(relocs: &[RelocationInfo], place: u64) -> usize {
    relocs.iter().position(|r| (r.r_address as u64) < place).unwrap_or(relocs.len())
}

fn distribute_in_runs(mut run: RelocationRun<'_>, pieces: &[Piece], sections: &mut [MachoSection]) {
    for &(start, end, index) in pieces.iter().rev() {
        let outside = from_place(run.entries, end);
        run.take_prefix(outside);
        let count = from_place(run.entries, start);
        let piece = run.take_prefix(count);
        sections[index].relocs = piece.entries.iter().map(|&r| moved(r, start)).collect();
        if let Some(values) = piece.values.filter(|v| !v.is_empty()) {
            sections[index].extras_mut().reloc_values = values.to_vec();
        }
    }
}

fn distribute_singly(
    relocs: &[RelocationInfo],
    values: Option<&[i32]>,
    pieces: &[Piece],
    sections: &mut [MachoSection],
) {
    for (index, &reloc) in relocs.iter().enumerate() {
        if let Some(&(start, _, piece)) = find_piece(pieces, reloc.r_address as u64) {
            sections[piece].relocs.push(moved(reloc, start));
            if let Some(values) = values {
                sections[piece].extras_mut().reloc_values.push(values[index]);
            }
        }
    }
}

/// The relocation counted from `start`.
fn moved(relocation: RelocationInfo, start: u64) -> RelocationInfo {
    RelocationInfo { r_address: relocation.r_address - start as i32, r_info: relocation.r_info }
}

/// Repoint every symbol at the atom that now contains it. This updates
/// `sym_sect`, NOT the on-disk n_sect byte, which cannot count past 255 and
/// would wrap on any object with that many atoms.
fn place_symbols(
    symbols: &[Nlist64],
    sections: &[MachoSection],
    pieces: &[Vec<Piece>],
    near: &mut [usize],
    sym_sect: &mut [InputSectionId],
) {
    for (sym, place) in symbols.iter().zip(sym_sect) {
        if sym.is_stab() || !sym.is_defined_sect() {
            continue;
        }
        let si = place.index();
        let Some(ps) = pieces.get(si) else { continue };
        let Some(&(start, _, first)) = ps.first() else { continue };
        // The offset is relative to the OLD section, whose base address
        // the first piece still carries.
        let base = sections[first].addr - start;
        let off = sym.n_value.saturating_sub(base);
        *place = InputSectionId::from_usize_unchecked(piece_at(ps, off, &mut near[si]));
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn relocation_distribution_preserves_pairs_order_and_range_boundaries() {
        use super::*;
        use bald_macho_types::ARM64_RELOC_ADDEND;
        let pieces = [(0, 8, 2), (8, 16, 0), (20, 24, 1)];
        let ordered: Vec<_> = [-1, 24, 23, 20, 19, 16, 15, 8, 8, 7, 0]
            .into_iter()
            .enumerate()
            .map(|(i, r_address)| RelocationInfo {
                r_address,
                r_info: if i == 7 { (ARM64_RELOC_ADDEND as u32) << 28 } else { i as u32 },
            })
            .collect();
        let reversed = ordered.iter().copied().rev().collect();
        let mut shuffled = ordered.clone();
        shuffled.rotate_left(3);
        for relocs in [ordered.clone(), reversed, shuffled, vec![ordered[7]], vec![]] {
            let mut sections: Vec<_> = (0..4)
                .map(|_| MachoSection {
                    segname: bald_macho_section_name::SectionName::literal("__TEXT"),
                    sectname: bald_macho_section_name::SectionName::literal("__text"),
                    addr: 0,
                    size: 0,
                    offset: 0,
                    align_pow2: 0,
                    flags: 0,
                    alignment_offset: 0,
                    input_section: InputSectionId::from_u32(0),
                    relocs: vec![],
                    extras: None,
                })
                .collect();
            let values: Vec<i32> = (0..relocs.len()).map(|i| 1000 + i as i32).collect();
            let expected: Vec<Vec<_>> = pieces
                .iter()
                .map(|&(start, end, _)| {
                    relocs
                        .iter()
                        .enumerate()
                        .filter_map(|(i, r)| {
                            let at = r.r_address as u64;
                            (at >= start && at < end).then(|| ((at - start) as i32, r.r_info, values[i]))
                        })
                        .collect()
                })
                .collect();
            let mut source = sections.pop().unwrap();
            source.relocs = relocs;
            distribute_relocations(&source, &pieces, &mut sections);
            for sec in &mut sections {
                assert!(sec.extras.is_none());
                sec.relocs.clear();
            }
            source.extras_mut().reloc_values = values;
            distribute_relocations(&source, &pieces, &mut sections);
            for (piece, expected) in pieces.iter().zip(expected) {
                let sec = &sections[piece.2];
                let actual: Vec<_> =
                    sec.relocs.iter().enumerate().map(|(i, r)| (r.r_address, r.r_info, sec.reloc_value(i))).collect();
                assert_eq!(actual, expected);
            }
        }
    }

    #[test]
    fn pieces_keep_rewritten_contents() {
        use super::*;
        let mut object = MachoObject::empty(bald_macho_types::CPU_TYPE_ARM64);
        let mut section = object.sections.pop().unwrap();
        section.size = 16;
        section.extras_mut().rewritten = Some((0..16).collect());
        cut(&mut object, vec![section], &[false], vec![vec![8]]);
        let contents: Vec<_> = object.sections.iter().map(|section| section.rewritten().unwrap()).collect();
        assert_eq!(contents, [[0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15]]);
    }
}
