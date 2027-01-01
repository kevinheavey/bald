use bald_binary_read::endian::Endian;
use bald_eh_frame_read::{Entry, Format, records};
use bald_elf_abi::Rela;
use bald_elf_types::Arch;
use bald_icf_relocations::field;
use bald_icf_types::{FdeRef, fde_identity_end, target_record::CompactTarget};
use bald_input_types::{InputSectionId, ObjectFile, SectionId};
use bald_reloc_records::Relocations;

/// Exact fold identity when the only relocation rewrites the entire PC field.
/// The FDE contributes its PC offset within the function and the bytes after
/// the field, without trailing DW_CFA_nop padding. Its CIE contributes every
/// byte. Both slices borrow the original unwind section.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PcOnly<'a> {
    pub kind: u32,
    pub anchor: u64,
    pub body: &'a [u8],
    pub cie: &'a [u8],
}

#[derive(Clone, Copy)]
pub enum Frame<'a> {
    PcOnly(PcOnly<'a>),
    /// Additional targets or a PC field whose input bits survive relocation.
    Relocated(FdeRef),
    /// LLD mode keeps a function whose CIE advertises an LSDA unique.
    Excluded,
}

/// A single in-place PC-relative record or the general index's frame slice.
pub enum Records<'link> {
    One(Frame<'link>),
    Slice(&'link [Frame<'link>]),
}

impl<'link> std::ops::Deref for Records<'link> {
    type Target = [Frame<'link>];
    #[inline]
    fn deref(&self) -> &Self::Target {
        match self {
            Records::One(f) => std::slice::from_ref(f),
            Records::Slice(s) => s,
        }
    }
}

/// A file's FDEs grouped by the section they describe, in record order.
/// Dense section offsets locate ranges without searching per candidate.
pub struct FdeIndex<'a> {
    /// For local runs offsets hold one-based row numbers. Their candidate
    /// spans point to the exact body bytes used for hashing and comparison.
    local: Option<&'a bald_input_types::LocalFrames<'a>>,
    offsets: Vec<u32>,
    fdes: Vec<Frame<'a>>,
    normalized: Vec<(SectionId, Vec<Rela>)>,
}
impl<'link> FdeIndex<'link> {
    fn new(
        section_count: usize,
        mut map: Vec<(u32, Frame<'link>)>,
        normalized: Vec<(SectionId, Vec<Rela>)>,
    ) -> Option<Self> {
        // Stable: each section keeps its original FDE record order.
        map.sort_by_key(|&(section, _)| section);
        let total = u32::try_from(map.len()).ok()?;
        let mut offsets = Vec::new();
        if !map.is_empty() {
            offsets.reserve_exact(section_count.checked_add(1)?);
            for (index, &(section, _)) in map.iter().enumerate() {
                let section = section as usize;
                if section >= section_count {
                    return None;
                }
                if offsets.len() <= section {
                    offsets.resize(section + 1, index as u32);
                }
            }
            offsets.resize(section_count + 1, total);
        }
        let fdes = map.into_iter().map(|(_, record)| record).collect();
        Some(Self { local: None, offsets, fdes, normalized })
    }

    /// The same stable relocation order used when recording FDE/CIE ranges.
    /// Already sorted sections keep their original borrowed representation.
    #[inline]
    pub fn relocations<'a>(&'a self, object: &ObjectFile<'a>, section: SectionId) -> Option<Relocations<'a>> {
        match self.normalized.iter().find(|(index, _)| *index == section) {
            Some((_, records)) => Some(Relocations::Full(records)),
            None => object.relas_for(section.index()).ok().copied(),
        }
    }

    /// Record range for a section, retaining the table's stable FDE order.
    #[inline]
    fn span(&self, section: SectionId) -> std::ops::Range<u32> {
        if let Some(run) = self.local {
            let at = self.offsets.get(section.index()).copied().unwrap_or_default();
            if at == 0 {
                return 0..0;
            }
            let end = run.rows[(at - 1) as usize].1;
            let from = if at == 1 { run.cie } else { run.rows[(at - 2) as usize].1 };
            let start = from + 12;
            return start..fde_identity_end(run.data, start as usize, end as usize) as u32;
        }
        match self.offsets.get(section.index()..).and_then(|tail| tail.get(..2)) {
            Some(pair) => pair[0]..pair[1],
            None => {
                let end = self.fdes.len() as u32;
                end..end
            }
        }
    }
    /// Resolve a candidate's cached record range without treating an
    /// out-of-bounds range as an empty unwind description.
    #[inline]
    fn checked_records<'a>(&'a self, span: &std::ops::Range<u32>) -> Option<Records<'a>> {
        if let Some(run) = self.local {
            if span.start == 0 {
                return (span.end == 0).then_some(Records::Slice(&[]));
            }
            let body = run.data.get(span.start as usize..span.end as usize)?;
            return Some(Records::One(Frame::PcOnly(PcOnly {
                anchor: 0,
                kind: run.kind,
                body,
                cie: &run.data[..run.cie as usize],
            })));
        }
        self.fdes.get(span.start as usize..span.end as usize).map(Records::Slice)
    }
}

pub struct Cand {
    pub frames: CandidateFrames,
    /// The function's associated .gcc_except_table section, when one
    /// exists. Byte-identical functions catching DIFFERENT types differ
    /// only here (the typeinfo lives in the LSDA, not the code) — folding
    /// across that difference silently rewrites catch behavior, so the
    /// LSDA is part of the identity: its bytes and relocation targets
    /// join the digest, the refinement, and the exact verify.
    pub lsda: Option<SectionId>,
    /// Masked-content + structure digest (round-0 class seed).
    pub seed: u64,
    /// One entry per relocation: the function's, then each FDE's and its
    /// CIE's but pc_begin (the LSDA pointer, the personality), then the
    /// LSDA's.
    pub targets: Vec<CompactTarget>,
}

/// Cache the span together with the section that selects its file.
/// Callers never supply an independent file number or record range.
///
/// ```compile_fail,E0616
/// use bald_icf_unwind::CandidateFrames;
/// fn detach(frames: &mut CandidateFrames) {
///     frames.span = 0..1;
/// }
/// ```
pub struct CandidateFrames {
    section: InputSectionId,
    span: std::ops::Range<u32>,
}

pub type FrameRecords<'a> = (&'a FdeIndex<'a>, Records<'a>);

impl CandidateFrames {
    #[inline]
    pub fn lookup<'a>(
        indexes: &'a [Option<FdeIndex<'a>>],
        section: InputSectionId,
    ) -> Option<(Self, &'a FdeIndex<'a>, Records<'a>)> {
        let index = indexes[section.file().index()].as_ref()?;
        let span = index.span(section.section());
        let records = index.checked_records(&span)?;
        Some((Self { section, span }, index, records))
    }

    #[inline]
    pub fn section(&self) -> InputSectionId {
        self.section
    }

    /// Select both files before checking either range, as in exact refinement.
    /// No section lookup is repeated for an already-built candidate.
    #[inline]
    pub fn pair<'a>(
        &self,
        other: &Self,
        indexes: &'a [Option<FdeIndex<'a>>],
    ) -> Option<(FrameRecords<'a>, FrameRecords<'a>)> {
        let (Some(left), Some(right)) = (&indexes[self.section.file().index()], &indexes[other.section.file().index()])
        else {
            return None;
        };
        let (Some(a), Some(b)) = (left.checked_records(&self.span), right.checked_records(&other.span)) else {
            return None;
        };
        Some(((left, a), (right, b)))
    }
}

fn cie_allows_folding(cie: &[u8], lld: bool) -> bool {
    !lld || cie.get(9..).is_some_and(|tail| {
        let augmentation = tail.split(|&byte| byte == 0).next().unwrap_or_default();
        !augmentation.contains(&b'L')
    })
}

/// With one CIE at zero and one PC relocation per FDE, pair the rows
/// directly with the records. Increasing retained section numbers let us
/// fill the final index in one pass. Otherwise restart the general walk.
fn one_cie<'link>(
    obj: &ObjectFile<'link>,
    arch: Arch,
    lld: bool,
    section: SectionId,
    candidate_count: usize,
    keep: &impl Fn(SectionId) -> bool,
) -> Option<FdeIndex<'link>> {
    let ei = section.index();
    let data = obj.section_bytes(ei).ok()?;
    let relas = obj.relas_for(ei).ok()?;
    if lld
        && let Some(run) = obj.frame_run(ei, data, relas)
        && field(arch, run.kind) == (4, 0)
    {
        if !cie_allows_folding(&data[..run.cie as usize], lld) {
            return None;
        }
        let mut offsets = vec![0u32; obj.sections.len()];
        for (index, &(target, _)) in run.rows.iter().enumerate() {
            let slot = offsets.get_mut(target as usize)?;
            if *slot != 0 {
                return None;
            }
            *slot = index as u32 + 1;
        }
        return Some(FdeIndex { local: Some(run), offsets, fdes: Vec::new(), normalized: Vec::new() });
    }
    let relas = *relas;
    let mut entries = records(data, if obj.big_endian { Endian::Big } else { Endian::Little });
    let Entry::Record(cie) = entries.next()?.ok()? else { return None };
    if cie.format() != Format::Dwarf32
        || !cie.is_cie()
        || !cie_allows_folding(cie.bytes(), lld)
        || data.len() > u32::MAX as usize
    {
        return None;
    }
    // A nonempty DWARF32 record takes at least eight bytes. The section
    // length bound above therefore also bounds every FDE index.
    let kind = relas.get(0)?.rtype();
    let (width, 0) = field(arch, kind) else { return None };
    let mut fdes = Vec::with_capacity(candidate_count.min(4096));
    let slots = obj.sections.len().checked_add(1)?;
    let mut offsets = Vec::with_capacity(slots);
    for row in relas {
        let Entry::Record(fde) = entries.next()?.ok()? else { return None };
        if fde.format() != Format::Dwarf32
            || fde.id() != fde.id_offset() as u64
            || fde.total_len() <= 8
            || row.r_offset != fde.offset() as u64 + 8
            || row.rtype() != kind
        {
            return None;
        }
        let si = row.sym() as usize;
        // An unattributable record excludes the file, even for discarded code.
        let symbol = obj.symbols.get(si)?;
        let target = obj.sym_real_section(si)?;
        if !keep(target) {
            continue;
        }
        let at = target.index();
        if at >= obj.sections.len() || at < offsets.len() {
            return None;
        }
        offsets.resize(at + 1, fdes.len() as u32);
        let start = (fde.offset() + 8 + width).min(fde.end());
        let end = fde_identity_end(data, start, fde.end());
        let anchor = symbol.st_value.wrapping_add(row.r_addend as u64);
        fdes.push(Frame::PcOnly(PcOnly { anchor, kind, cie: cie.bytes(), body: &data[start..end] }));
    }
    if !matches!(entries.next(), None | Some(Ok(Entry::Terminator { .. }))) {
        return None;
    }
    offsets.resize(slots, fdes.len() as u32);
    Some(FdeIndex { local: None, offsets, fdes, normalized: Vec::new() })
}

/// Per-section FDE attribution for one file: each FDE's pc_begin relocation
/// resolved to its target section. None when .eh_frame does not parse
/// cleanly — an FDE we cannot attribute could belong to any section, so the
/// whole file is then ineligible.
pub fn fde_index<'link>(
    obj: &ObjectFile<'link>,
    arch: Arch,
    lld: bool,
    eh_frames: &[SectionId],
    candidate_count: usize,
    keep: impl Fn(SectionId) -> bool,
) -> Option<FdeIndex<'link>> {
    if let &[section] = eh_frames
        && let Some(index) = one_cie(obj, arch, lld, section, candidate_count, &keep)
    {
        return Some(index);
    }
    let mut map: Vec<(u32, Frame<'link>)> = Vec::new();
    let mut normalized = Vec::new();
    for &section in eh_frames {
        let ei = section.index();
        let bytes = obj.section_bytes(ei).ok()?;
        let relas = obj.relas_for(ei).ok()?;
        let mut owned = None;
        let relas = if relas.is_sorted_by_key(|row| row.r_offset) {
            *relas
        } else {
            let mut records = relas.to_vec();
            // Equal offsets may describe a sequence of relocation operations.
            records.sort_by_key(|record| record.r_offset);
            owned = Some(records);
            Relocations::Full(owned.as_ref()?)
        };
        u32::try_from(relas.len()).ok()?;
        // CIEs arrive in offset order. Most FDEs use the latest one.
        let mut cies = Vec::new();
        // Records come in offset order, so in a sorted table each one's
        // relocations start where the previous record's search stopped.
        let mut cursor = 0usize;
        let mut range = |offset: u32, len: u32| {
            let (start, end) = (u64::from(offset), u64::from(offset) + u64::from(len));
            while relas.get(cursor).is_some_and(|rela| rela.r_offset < start) {
                cursor += 1;
            }
            let first = cursor;
            while relas.get(cursor).is_some_and(|rela| rela.r_offset < end) {
                cursor += 1;
            }
            (first as u32, (cursor - first) as u32)
        };
        for entry in records(bytes, if obj.big_endian { Endian::Big } else { Endian::Little }) {
            let record = match entry.ok()? {
                Entry::Terminator { .. } => break,
                Entry::Record(record) => record,
            };
            if record.format() != Format::Dwarf32 {
                return None; // 64-bit DWARF records: out of scope
            }
            let pos = record.offset();
            let pos_u32 = u32::try_from(pos).ok()?;
            let record_len = u32::try_from(record.total_len()).ok()?;
            if record.is_cie() {
                let cie = &bytes[pos..record.end()];
                // Check the augmentation once, even when thousands of FDEs
                // share a CIE. Short CIEs were already ineligible in LLD mode.
                let allowed = cie_allows_folding(cie, lld);
                cies.push((pos_u32, record_len, range(pos_u32, record_len), allowed));
            } else {
                let cie_off = u32::try_from(record.id_offset()).ok()?.checked_sub(record.id().try_into().ok()?)?;
                let &(_, cie_len, cie_relas, allowed) = match cies.last() {
                    Some(last) if last.0 == cie_off => last,
                    _ => &cies[cies.binary_search_by_key(&cie_off, |entry| entry.0).ok()?],
                };
                let fde_relas = range(pos_u32, record_len);
                // pc_begin follows the record's CIE-pointer field.
                let want = (record.id_offset() + 4) as u64;
                let (first, count) = fde_relas;
                let r = if count == 1 {
                    relas.get(first as usize).filter(|r| r.r_offset == want)?
                } else {
                    relas.slice(first as usize..(first + count) as usize).iter().find(|r| r.r_offset == want)?
                };
                let si = r.sym() as usize;
                if si >= obj.symbols.len() {
                    return None;
                }
                let target = obj.sym_real_section(si)?;
                // Validate every record above, including non-candidates: an
                // unattributable FDE still makes the whole file ineligible.
                if !keep(target) {
                    continue;
                }
                if map.is_empty() {
                    map.reserve(candidate_count.min(4096));
                }
                // A sole relocation has to be the PC just validated above.
                // Its kind determines the width and the surviving bits. Equal
                // records thus take the same path even across input files.
                let frame = if !allowed {
                    Frame::Excluded
                } else if count == 1
                    && cie_relas.1 == 0
                    && let (width, 0) = field(arch, r.rtype())
                {
                    let start = (want as usize + width).min(record.end());
                    let end = fde_identity_end(bytes, start, record.end());
                    let anchor = obj.symbols[si].st_value.wrapping_add(r.r_addend as u64);
                    Frame::PcOnly(PcOnly {
                        anchor,
                        kind: r.rtype(),
                        body: &bytes[start..end],
                        cie: &bytes[cie_off as usize..(cie_off + cie_len) as usize],
                    })
                } else {
                    Frame::Relocated(FdeRef {
                        eh_shndx: section,
                        off: pos_u32,
                        len: record_len,
                        cie_off,
                        cie_len,
                        relocations_sorted: true,
                        fde_relas,
                        cie_relas,
                    })
                };
                map.push((target.index() as u32, frame));
            }
        }
        if let Some(records) = owned {
            normalized.push((section, records));
        }
    }
    FdeIndex::new(obj.sections.len(), map, normalized)
}

#[cfg(test)]
mod tests;
