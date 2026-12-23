//! Exception metadata is part of a function's identity, even when its
//! instructions never refer to it. Borrow LSDA bytes and append their
//! dependencies to the handler's existing refinement node.

use bald_binary_read::read_u64_le;
use bald_macho_icf_types::RefinementTarget;
use bald_macho_icf_types::metadata::{
    ExceptionTable, InlineRecords, MetadataRange, ObjectUnwind, PendingMetadataRange, PlainFrames, RelocationOrder,
    UnwindRecord, UnwindRecords,
};
use bald_macho_ids::{InputSectionId, ObjectId, SymbolId};
use bald_macho_input::MachoObject;
use bald_macho_types::{RelocationInfo, UNWIND_ARM64_MODE_DWARF, UNWIND_MODE_MASK, UNWIND_X86_64_MODE_DWARF};

fn pointer(object: &MachoObject, bytes: &[u8], relocation: RelocationInfo) -> Option<(InputSectionId, u64)> {
    let value = read_u64_le(bytes, usize::try_from(relocation.r_address).ok()?)?;
    let (target, address) = if relocation.is_extern() {
        let index = relocation.symbolnum() as usize;
        let symbol = object.symbols.get(index)?;
        if !symbol.is_defined_sect() {
            return None;
        }
        (*object.sym_sect.get(index)?, symbol.n_value.checked_add(value)?)
    } else {
        (InputSectionId::from_macho_ordinal(relocation.symbolnum())?, value)
    };
    Some((target, address.checked_sub(object.sections.get(target.index())?.addr)?))
}

enum ScannedTable {
    Ready(ExceptionTable),
    Pending { range: PendingMetadataRange, personality: Option<SymbolId> },
}

// Equal record layouts let Vec collect the prepared records in the scan allocation.
const _: () = {
    assert!(size_of::<UnwindRecord<ScannedTable>>() == size_of::<UnwindRecord>());
    assert!(align_of::<UnwindRecord<ScannedTable>>() == align_of::<UnwindRecord>());
};

pub(crate) fn scan<const SCREENED: bool>(
    object: &MachoObject,
    code: &[usize],
    oi: ObjectId,
    names: super::Bindings<'_>,
    ids: &[u32],
) -> ObjectUnwind {
    if code.is_empty() {
        return ObjectUnwind::default();
    }
    let mut plain = Vec::new();
    let mut records = InlineRecords::Empty;
    let selected = |function: InputSectionId| {
        if SCREENED {
            code.binary_search(&function.index()).is_ok()
        } else {
            ids.get(function.index()).is_some_and(|&id| id != u32::MAX)
        }
    };
    let mut boundaries = InlineRecords::Empty;
    let mut first_order = None;
    let mut orders = Vec::new();
    let mut pointer_symbol = object.pointer_symbols();
    for section in object.sections.iter().filter(|s| s.is_section(bald_macho_types::SectionKind::CompactUnwind)) {
        let bytes = object.section_bytes(section);
        // Ordinary frames need just two exact scalars. Walk their function
        // relocations directly, without building exception records or targets.
        if section.relocs.iter().all(|r| r.r_address % 32 == 0) {
            for &r in &section.relocs {
                let Some((function, offset)) = pointer(object, bytes, r) else {
                    continue;
                };
                if selected(function) {
                    plain_frame((object, oi), &mut plain, function, offset, bytes, r.r_address as usize);
                }
            }
            continue;
        }
        let mut single = [[None; 3]];
        let mut multiple = Vec::new();
        let relocs = if bytes.len() == 32 {
            &mut single[..]
        } else {
            multiple.resize(bytes.len() / 32, [None; 3]);
            &mut multiple[..]
        };
        for r in &section.relocs {
            let Ok(address) = usize::try_from(r.r_address) else {
                continue;
            };
            let field = match address % 32 {
                0 => 0,
                16 => 1,
                24 => 2,
                _ => continue,
            };
            if let Some(record) = relocs.get_mut(address / 32) {
                record[field].get_or_insert(r);
            }
        }
        if relocs.len() > 1 {
            let count = relocs.iter().filter(|r| r[1].is_some() || r[2].is_some()).count();
            let capacity = count.min(code.len());
            if matches!(records, InlineRecords::Empty) && capacity > 1 {
                records = InlineRecords::Many(Vec::with_capacity(capacity));
            }
            match &mut boundaries {
                InlineRecords::Empty if count > 1 => boundaries = InlineRecords::Many(Vec::with_capacity(count)),
                InlineRecords::Many(boundaries) => boundaries.reserve(count),
                InlineRecords::Empty | InlineRecords::One(_) => {}
            }
        }
        for (index, [function, personality, lsda]) in relocs.iter().copied().enumerate() {
            let Some((function, offset)) = function.and_then(|&r| pointer(object, bytes, r)) else {
                continue;
            };
            if personality.is_none() && lsda.is_none() {
                if selected(function) {
                    plain_frame((object, oi), &mut plain, function, offset, bytes, index * 32);
                }
                continue;
            }
            let lsda = lsda.and_then(|&r| pointer(object, bytes, r));
            if let Some((section, offset)) = lsda {
                boundaries.push((section.index(), offset));
            }
            if !selected(function) {
                continue;
            }
            let personality = personality.and_then(|r| pointer_symbol(bytes, r));
            let lsda = match lsda {
                None => ScannedTable::Ready(ExceptionTable::Absent(personality)),
                Some((id, offset)) => {
                    let section = &object.sections[id.index()];
                    let range = PendingMetadataRange::new(id, section, offset, || {
                        if section.relocs.len() < 2 {
                            return RelocationOrder::Ascending;
                        }
                        // Most objects have one LSDA section. Cache its order inline.
                        let (first, order) =
                            *first_order.get_or_insert_with(|| (id, RelocationOrder::of(&section.relocs)));
                        if first == id {
                            return order;
                        }
                        if bytes.len() == 32 {
                            return RelocationOrder::of(&section.relocs);
                        }
                        if orders.is_empty() {
                            orders.resize(object.sections.len(), None);
                        }
                        *orders[id.index()].get_or_insert_with(|| RelocationOrder::of(&section.relocs))
                    });
                    match range {
                        Some(range) => ScannedTable::Pending { range, personality },
                        None => ScannedTable::Ready(ExceptionTable::Unsupported(personality)),
                    }
                }
            };
            let [offset, encoding_length] =
                frame_identity((object, oi), function, offset, read_u64_le(bytes, index * 32 + 8).unwrap());
            records.push(UnwindRecord { function: function.index(), offset, encoding_length, lsda });
        }
    }
    if records.as_slice().is_empty() {
        return ObjectUnwind { plain, exceptions: UnwindRecords::Empty };
    }
    ObjectUnwind { plain, exceptions: finish_tables(object, oi, names, ids, records, boundaries) }
}

fn finish_tables(
    object: &MachoObject,
    oi: ObjectId,
    names: super::Bindings<'_>,
    ids: &[u32],
    records: InlineRecords<UnwindRecord<ScannedTable>>,
    mut boundaries: InlineRecords<(usize, u64)>,
) -> UnwindRecords {
    let boundaries = match &mut boundaries {
        InlineRecords::Many(values) => {
            values.sort_unstable();
            values.dedup();
            values.as_slice()
        }
        // A table can only be clipped when there is another start in the same section.
        InlineRecords::Empty | InlineRecords::One(_) => &[],
    };
    let mut next_boundary = 0;
    let mut previous: Option<MetadataRange> = None;
    let mut finish = |record: UnwindRecord<ScannedTable>| {
        let lsda = match record.lsda {
            ScannedTable::Ready(table) => table,
            ScannedTable::Pending { mut range, personality } => {
                let key = (range.section().index(), u64::from(range.start()));
                if previous.is_some_and(|prev| {
                    (prev.section().index(), prev.start()) > (range.section().index(), range.start())
                }) {
                    next_boundary = boundaries.partition_point(|&boundary| boundary <= key);
                } else {
                    while boundaries.get(next_boundary).is_some_and(|&boundary| boundary <= key) {
                        next_boundary += 1;
                    }
                }
                if let Some(&(section, offset)) = boundaries.get(next_boundary)
                    && section == range.section().index()
                {
                    range.limit_end(offset);
                }
                let range = range.prepare(object, previous);
                previous = Some(range);
                if let Some(words) = range.inline_signature(object)
                    && let Some(symbol) = personality
                    && let Some(RefinementTarget::Name(personality)) = table_target(
                        object,
                        oi,
                        names,
                        ids,
                        &RelocationInfo { r_address: 0, r_info: symbol.get() | (1 << 27) },
                    )
                    && let Some(r) = range.relocations(object).next()
                    && let Some(RefinementTarget::Name(exception)) =
                        super::target_of(object, oi, names, ids, r, Some(&object.sections[range.section().index()]))
                {
                    ExceptionTable::Inline { words, names: [personality, exception] }
                } else {
                    ExceptionTable::Borrowed { range, personality }
                }
            }
        };
        UnwindRecord { function: record.function, offset: record.offset, encoding_length: record.encoding_length, lsda }
    };
    match records {
        InlineRecords::Empty => InlineRecords::Empty,
        InlineRecords::One(record) => InlineRecords::One(finish(record)),
        InlineRecords::Many(records) => {
            let mut records: Vec<_> = records.into_iter().map(finish).collect();
            records.sort_by_key(|record| record.function);
            InlineRecords::Many(records)
        }
    }
}

/// A frame in the DWARF mode keeps its CFI and LSDA in `__eh_frame`, which
/// nothing here compares, so it gets an identity no other frame shares: two
/// such functions with the same code can still unwind differently.
fn frame_identity(
    (object, oi): (&MachoObject, ObjectId),
    function: InputSectionId,
    offset: u64,
    encoding_length: u64,
) -> [u64; 2] {
    let dwarf = if object.cputype & 0xff == 12 { UNWIND_ARM64_MODE_DWARF } else { UNWIND_X86_64_MODE_DWARF };
    if (encoding_length >> 32) as u32 & UNWIND_MODE_MASK == dwarf {
        [u64::MAX - oi.index() as u64, function.index() as u64]
    } else {
        [offset, encoding_length]
    }
}

/// The candidates, sorted, that `__eh_frame` describes and no compact-unwind
/// record does. An object holds both kinds when `-r` merged one of each.
/// Nothing compares their CFI and LSDAs, so none may fold.
pub(crate) fn only_framed(object: &MachoObject, unwind: &ObjectUnwind, ids: &[u32]) -> Vec<usize> {
    let mut framed = Vec::new();
    for section in object.sections.iter().filter(|s| s.is_section(bald_macho_types::SectionKind::EhFrame)) {
        // An FDE names its function by an unsigned relocation, whose other
        // uses there, LSDAs and personalities, need no telling apart.
        framed.extend(section.relocs.iter().filter(|r| r.r_type() == 0).filter_map(|r| {
            let function = if r.is_extern() {
                let index = r.symbolnum() as usize;
                object.symbols.get(index)?.is_defined_sect().then(|| object.sym_sect[index])?
            } else {
                InputSectionId::from_macho_ordinal(r.symbolnum())?
            };
            let recorded = || {
                !unwind.plain(function).is_empty()
                    || unwind
                        .exceptions
                        .as_slice()
                        .binary_search_by_key(&function.index(), |record| record.function)
                        .is_ok()
            };
            (ids.get(function.index()).is_some_and(|&id| id != u32::MAX) && !recorded()).then(|| function.index())
        }));
    }
    framed.sort_unstable();
    framed.dedup();
    framed
}

fn plain_frame(
    (object, oi): (&MachoObject, ObjectId),
    frames: &mut Vec<PlainFrames>,
    function: InputSectionId,
    offset: u64,
    bytes: &[u8],
    record: usize,
) {
    let Some(encoding_length) = read_u64_le(bytes, record + 8) else {
        return;
    };
    if frames.is_empty() {
        frames.resize_with(object.sections.len(), PlainFrames::default);
    }
    frames[function.index()].push(frame_identity((object, oi), function, offset, encoding_length));
}

#[inline]
pub(crate) fn target_count(object: &MachoObject, record: &UnwindRecord) -> usize {
    match &record.lsda {
        ExceptionTable::Inline { .. } => 1,
        ExceptionTable::Borrowed { range, .. } => 2 + range.relocations(object).count(),
        ExceptionTable::Absent(None) => 1,
        ExceptionTable::Absent(Some(_)) | ExceptionTable::Unsupported(_) => 2,
    }
}

pub(crate) fn append(
    object: &MachoObject,
    oi: ObjectId,
    names: super::Bindings<'_>,
    ids: &[u32],
    record: &UnwindRecord,
    index: u32,
    targets: &mut Vec<RefinementTarget>,
) {
    targets.push(RefinementTarget::Metadata(index));
    if matches!(record.lsda, ExceptionTable::Inline { .. } | ExceptionTable::Absent(None)) {
        return;
    }
    targets.push(
        record
            .personality()
            .and_then(|symbol| {
                table_target(object, oi, names, ids, &RelocationInfo { r_address: 0, r_info: symbol.get() | (1 << 27) })
            })
            .unwrap_or(RefinementTarget::Constant(u64::MAX)),
    );
    if let ExceptionTable::Borrowed { range, .. } = &record.lsda {
        targets.extend(range.relocations(object).map(|r| {
            super::target_of(object, oi, names, ids, r, Some(&object.sections[range.section().index()]))
                .unwrap_or(RefinementTarget::Missing)
        }));
    }
}

fn table_target(
    object: &MachoObject,
    oi: ObjectId,
    names: super::Bindings<'_>,
    ids: &[u32],
    relocation: &RelocationInfo,
) -> Option<RefinementTarget> {
    super::target_of(object, oi, names, ids, relocation, None)
}
