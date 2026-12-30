//! Where the sections of an object are cut.

use bald_macho_atom_cut::{holds_numbers, number_size};
use bald_macho_input::{MachoObject, MachoSection};
use bald_macho_types::{
    MH_SUBSECTIONS_VIA_SYMBOLS, N_ALT_ENTRY, Nlist64, S_CSTRING_LITERALS, S_LITERAL_POINTERS, S_THREAD_LOCAL_VARIABLES,
    SectionKind, Segment,
};

/// A narrow split always cuts functions. Shared-string marks apply only
/// when splitting literals as well.
#[derive(Clone, Copy)]
pub(crate) enum Narrow<'a> {
    Functions { unexported: bool },
    WithLiterals { unexported: bool, shared: Option<&'a [Vec<bool>]> },
}

impl Narrow<'_> {
    pub(crate) fn split_literals(self) -> bool {
        matches!(self, Self::WithLiterals { .. })
    }

    pub(crate) fn shares_numbers(self) -> bool {
        matches!(self, Self::WithLiterals { shared: Some(_), .. })
    }

    /// Whether the symbol at `index` gets an atom of its own.
    pub(crate) fn wants(self, obj: &MachoObject, index: usize) -> bool {
        let symbol = &obj.symbols[index];
        let weak = symbol.is_ext() && symbol.is_weak_def();
        let (Self::Functions { unexported } | Self::WithLiterals { unexported, .. }) = self;
        if !unexported || weak {
            return weak;
        }
        if symbol.is_ext() { symbol.is_private_ext() } else { obj.name_start_at(index) != b'l' }
    }
}

/// Whether each symbol of the section can be allocated on its own.
pub(crate) fn is_large_bss(sec: &MachoSection) -> bool {
    sec.is_zerofill() && sec.size > i32::MAX as u64
}

/// Whether a section may be cut into per-symbol atoms.
///
/// Data counts, not just code. Dead-stripping at whole-`__const` granularity
/// keeps every constant any surviving object contributed, and drags the code
/// those constants point at back in with them.
///
/// Literal boundaries come from their type, rather than their symbols.
/// Unwind records and literal pointer tables remain indivisible here.
pub(crate) fn can_split(sec: &MachoSection) -> bool {
    if sec.size == 0 || sec.in_segment(Segment::Ld) {
        return false;
    }
    if sec.is_section(SectionKind::CompactUnwind) || sec.is_section(SectionKind::EhFrame) {
        return false;
    }
    if sec.sect_type() == S_LITERAL_POINTERS {
        return false;
    }
    true
}

/// Whether a split could cut anything, so that `obj` has to be looked at.
pub(crate) fn may_cut(obj: &MachoObject, narrow: Option<Narrow<'_>>, large_bss: bool) -> bool {
    if large_bss {
        return true;
    }
    let Some(narrow) = narrow else {
        return obj.flags & MH_SUBSECTIONS_VIA_SYMBOLS != 0 || obj.sections.iter().any(holds_literals);
    };
    // An object with no weak function has nothing to cut, and need not
    // have its relocations scanned.
    for sec in &obj.sections {
        if narrow.split_literals()
            && (sec.sect_type() == S_CSTRING_LITERALS
                || holds_string_objects(sec)
                || narrow.shares_numbers() && holds_numbers(sec))
        {
            return true;
        }
    }
    if obj.flags & MH_SUBSECTIONS_VIA_SYMBOLS == 0 && !obj.sections.iter().any(holds_literals) {
        return false;
    }
    for index in 0..obj.symbols.len() {
        if narrow.wants(obj, index)
            && obj.symbols[index].is_defined_sect()
            && obj.sections.get(obj.sym_sect[index].index()).is_some_and(can_split)
        {
            return true;
        }
    }
    false
}

/// Whether the section holds C strings or numbers.
fn holds_literals(sec: &MachoSection) -> bool {
    sec.sect_type() == S_CSTRING_LITERALS || number_size(sec.sect_type()).is_some()
}

/// Which sections of `old`, those of `obj`, are not cut.
///
/// A section-based relocation names its target by SECTION INDEX, and
/// splitting renumbers every section after the first one it cuts (both
/// fields of a `__compact_unwind` record are of this kind). Each one is
/// either RESOLVABLE, an 8-byte absolute whose field holds the target
/// address, so the exact atom is knowable, or not, in which case `cut`
/// leaves the section it points into whole.
pub(crate) fn kept(obj: &MachoObject, old: &[MachoSection], keep_lsda: bool) -> Vec<bool> {
    let subsections = obj.flags & MH_SUBSECTIONS_VIA_SYMBOLS != 0;
    let mut keep_whole = Vec::with_capacity(old.len());
    for sec in old {
        keep_whole.push(is_whole(sec, subsections) || keep_lsda && holds_exception_tables(sec));
    }
    if keep_lsda {
        // Weak tables get atoms of their own.
        for (index, symbol) in obj.symbols.iter().enumerate() {
            if symbol.is_defined_sect() && symbol.is_weak_def() {
                let section = obj.sym_sect[index].index();
                if holds_exception_tables(&old[section]) {
                    keep_whole[section] = is_whole(&old[section], subsections);
                }
            }
        }
    }
    keep_whole
}

fn holds_exception_tables(sec: &MachoSection) -> bool {
    sec.in_segment(Segment::Text) && sec.sectname == "__gcc_except_tab"
}

/// Whether the section is never cut, in an object with or without
/// `MH_SUBSECTIONS_VIA_SYMBOLS`.
fn is_whole(sec: &MachoSection, subsections: bool) -> bool {
    if !can_split(sec) || !subsections && !is_large_bss(sec) && !holds_literals(sec) {
        return true;
    }
    if sec.sect_type() != S_THREAD_LOCAL_VARIABLES {
        return false;
    }
    // A malformed field crossing a descriptor boundary is valid
    // at section scope. Keep that scope when atomizing TLV data.
    sec.relocs.iter().any(|r| r.r_address as usize % 24 + r.field_width() > 24)
}

/// Whether the section holds Objective-C or Swift string objects. A type that
/// says what the section's records are counts for more than its name.
pub(crate) fn holds_string_objects(sec: &MachoSection) -> bool {
    sec.sectname == "__cfstring" && sec.segname == "__DATA" && !sec.is_zerofill() && !holds_literals(sec)
}

/// The offsets at which each section of `old`, the sections of `obj`, is cut:
/// where a symbol starts, or, for C strings, after each terminator. Interior
/// string symbols do not create cuts.
pub(crate) fn offsets(
    obj: &MachoObject,
    narrow: Option<Narrow<'_>>,
    old: &[MachoSection],
    keep_whole: &[bool],
    large_bss: bool,
) -> Vec<Vec<u64>> {
    let mut cuts: Vec<Vec<u64>> = vec![Vec::new(); old.len()];
    if let Some(narrow) = narrow {
        weak_function_cuts(obj, narrow, old, keep_whole, &mut cuts);
    }
    for (si, sec) in old.iter().enumerate() {
        if !keep_whole[si] {
            record_cuts(obj.data, narrow, si, sec, &mut cuts[si]);
        }
    }
    // Narrow function cuts are already in place. Only these links can
    // make additional cuts from symbol addresses.
    if narrow.is_none() || large_bss {
        symbol_cuts(obj, narrow.is_none(), old, keep_whole, &mut cuts);
    }
    cuts
}

/// Cuts around the records of a section that consists of them.
fn record_cuts(data: &[u8], narrow: Option<Narrow<'_>>, si: usize, sec: &MachoSection, cuts: &mut Vec<u64>) {
    if narrow.is_none()
        && let Some(width) = number_size(sec.sect_type())
    {
        if sec.size.is_multiple_of(width) {
            every(width, sec.size, cuts);
        }
        return;
    }
    if narrow.is_some_and(|mode| !mode.split_literals()) {
        return;
    }
    if holds_string_objects(sec) {
        every(32, sec.size, cuts);
        return;
    }
    if sec.size == 0 {
        return;
    }
    // Shared marks are around each literal that may fold.
    let shared = match narrow {
        Some(Narrow::WithLiterals { shared: Some(shared), .. }) => shared.get(si),
        _ => None,
    };
    if let Some(shared) = shared
        && holds_numbers(sec)
        && let Some(width) = number_size(sec.sect_type())
    {
        shared_numbers(width, sec.size, shared, cuts);
        return;
    }
    strings(data, sec, shared, cuts);
}

/// Cuts of a section that isn't empty, if it holds C strings.
fn strings(data: &[u8], sec: &MachoSection, shared: Option<&Vec<bool>>, cuts: &mut Vec<u64>) {
    if sec.sect_type() == S_CSTRING_LITERALS {
        let bytes = &data[sec.offset as usize..sec.offset as usize + sec.size as usize];
        match shared {
            // Only a byte-aligned section keeps runs of strings.
            Some(shared) if sec.align_pow2 == 0 => shared_strings(bytes, shared, cuts),
            _ => every_string(bytes, cuts),
        }
    }
}

/// Cut after each terminator. The last one ends the section and needs no cut.
fn every_string(bytes: &[u8], cuts: &mut Vec<u64>) {
    for index in memchr::memchr_iter(0, &bytes[..bytes.len() - 1]) {
        cuts.push(index as u64 + 1);
    }
}

/// Cut a section of `size` bytes at each multiple of `width`.
fn every(width: u64, size: u64, cuts: &mut Vec<u64>) {
    let count = size.div_ceil(width);
    cuts.reserve(count as usize);
    for index in 1..count {
        cuts.push(index * width);
    }
}

/// Cut around the numbers that `shared` marks; the section's ends need no cut.
fn shared_numbers(width: u64, size: u64, shared: &[bool], cuts: &mut Vec<u64>) {
    for (index, &shared) in shared.iter().enumerate() {
        if shared {
            let start = index as u64 * width;
            if start != 0 && start < size {
                cuts.push(start);
            }
            let end = start + width;
            if end < size {
                cuts.push(end);
            }
        }
    }
}

/// Cut around the strings that `shared` marks; the section's ends need no cut.
fn shared_strings(bytes: &[u8], shared: &[bool], cuts: &mut Vec<u64>) {
    let mut ends = memchr::memchr_iter(0, &bytes[..bytes.len() - 1]);
    let mut start = 0;
    for &shared in shared {
        let end = ends.next().map_or(bytes.len(), |index| index + 1);
        if shared {
            if start != 0 {
                cuts.push(start as u64);
            }
            if end != bytes.len() {
                cuts.push(end as u64);
            }
        }
        start = end;
    }
}

/// The section of a symbol that can start an atom, and its offset there.
fn place(obj: &MachoObject, old: &[MachoSection], index: usize) -> Option<(usize, u64)> {
    let sym: &Nlist64 = &obj.symbols[index];
    // An alternate entry lies inside the atom before it. Cutting there
    // lets dead stripping keep a Swift metadata record's address point
    // but drop the words before it, which the runtime reads.
    if sym.is_stab() || !sym.is_defined_sect() || sym.n_desc & N_ALT_ENTRY != 0 {
        return None;
    }
    let si = obj.sym_sect[index].index();
    let sec = old.get(si)?;
    let offset = sym.n_value.checked_sub(sec.addr)?;
    if offset <= sec.size { Some((si, offset)) } else { None }
}

/// Cuts where symbols are, only in large zero-filled sections unless `all`.
fn symbol_cuts(obj: &MachoObject, all: bool, old: &[MachoSection], keep_whole: &[bool], cuts: &mut [Vec<u64>]) {
    for index in 0..obj.symbols.len() {
        // Zero is implicit. Only interior symbols can cause a split;
        // aliases at the section start need no cut-vector allocation.
        if let Some((si, offset)) = place(obj, old, index)
            && offset != 0
            && !keep_whole[si]
            && (all || old[si].is_zerofill())
            && !holds_records(&old[si])
        {
            cuts[si].push(offset);
        }
    }
}

/// Whether the section's type tells where its records are. C strings are
/// indivisible NUL-terminated fragments. A symbol may name an interior byte;
/// cutting there would let folding or GC detach the suffix from the string
/// whose address the program uses.
fn holds_records(sec: &MachoSection) -> bool {
    holds_literals(sec) || holds_string_objects(sec)
}

/// Whether a record starts at `offset`, which is not 0, or `sec` has none.
fn starts_record(data: &[u8], sec: &MachoSection, offset: u64) -> bool {
    if let Some(width) = number_size(sec.sect_type()) {
        return offset.is_multiple_of(width);
    }
    if sec.sect_type() == S_CSTRING_LITERALS {
        return data[sec.offset as usize + offset as usize - 1] == 0;
    }
    !holds_string_objects(sec) || offset.is_multiple_of(32)
}

/// What starts at an offset: whether it gets an atom of its own, and whether
/// that comes from an external symbol.
type Start = (u64, bool, bool);

/// What the symbol at `index` starts, and in which section.
fn start(
    obj: &MachoObject,
    narrow: Narrow<'_>,
    old: &[MachoSection],
    keep_whole: &[bool],
    index: usize,
) -> Option<(usize, Start)> {
    let (si, offset) = place(obj, old, index)?;
    let external = obj.symbols[index].is_ext();
    // Local code labels can sit inside a function. In data, they also
    // name standalone constants after a weak definition.
    if keep_whole[si] || old[si].is_code() && !external && obj.name_start_at(index) == b'l' {
        return None;
    }
    Some((si, (offset, narrow.wants(obj, index), external)))
}

/// Cuts around weak definitions: at their start and at the next atom.
fn weak_function_cuts(
    obj: &MachoObject,
    narrow: Narrow<'_>,
    old: &[MachoSection],
    keep_whole: &[bool],
    cuts: &mut [Vec<u64>],
) {
    // Per section, every symbol that starts an atom.
    let mut starts: Vec<Vec<Start>> = vec![Vec::new(); old.len()];
    for index in 0..obj.symbols.len() {
        if let Some((si, start)) = start(obj, narrow, old, keep_whole, index) {
            starts[si].push(start);
        }
    }
    for (si, mut starts) in starts.into_iter().enumerate() {
        if !starts.iter().any(|&(_, weak, _)| weak) {
            continue;
        }
        // Local and external symbols are each often in order already, which
        // only a stable sort makes use of.
        starts.sort_by_key(|start| start.0);
        around(obj.data, &old[si], &starts, &mut cuts[si]);
    }
}

/// Cut around what gets an atom of its own, given all starts in order.
fn around(data: &[u8], sec: &MachoSection, starts: &[Start], cuts: &mut Vec<u64>) {
    let mut before = false;
    let mut index = 0;
    while index < starts.len() {
        let (offset, mut weak, mut external) = starts[index];
        index += 1;
        // Local aliases do not override the weakness of the external owner.
        while index < starts.len() && starts[index].0 == offset {
            let (_, next_weak, next_external) = starts[index];
            if next_external || !external {
                weak = next_weak && (weak || external != next_external);
                external |= next_external;
            }
            index += 1;
        }
        if offset != 0 && (weak || before) && starts_record(data, sec, offset) {
            cuts.push(offset);
        }
        before = weak;
    }
}
