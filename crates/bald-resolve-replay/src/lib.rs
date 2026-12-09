//! What both symbol-db resolvers share: a row's position and name, whether
//! a definition was dropped, a plain name's record from its one definition
//! and its references' facts, and the walk's rules replayed over one
//! flagged name's occurrences (`replay`).
use bald_elf_types::{SHF_EXCLUDE, STB_WEAK};
use bald_global_record::{Definition, PositionalHistory, RANK_STRONG, RANK_WEAK, StrongReference, TLS_PLAIN_REFERENCE};
use bald_global_table::Global;
use bald_input_types::{FileId, FileRef, GlobalId, InputSymbolId};

pub mod replay;

pub const ROW_BITS: u32 = 28;

/// An occurrence's input position; smaller is earlier.
#[inline]
pub fn position(file: usize, row: usize) -> u64 {
    debug_assert!(row < 1 << ROW_BITS);
    ((file as u64) << ROW_BITS) | row as u64
}

/// Whether a defined row is no definition at all for resolution: its
/// section was discarded with a COMDAT group or by `SHF_EXCLUDE`.
#[inline]
pub fn dropped(file: FileRef<'_>, symbol: usize, mask: Option<&[bool]>, excludes: bool) -> bool {
    (mask.is_some() || excludes)
        && file.sym_real_section(symbol).is_some_and(|section| {
            mask.is_some_and(|mask| mask[section.index()])
                || (excludes && file.sections[section.index()].sh_flags & SHF_EXCLUDE != 0)
        })
}

#[inline]
pub fn excludes(file: FileRef<'_>, relocatable: bool, lld: bool) -> bool {
    !relocatable && file.section_features.has_excluded(lld)
}

/// The name of a global row; empty for an empty or unreadable one.
#[inline]
pub fn row_name<'link>(file: FileRef<'link>, row: usize) -> &'link [u8] {
    let len = file.gsym_meta_all()[row].len as usize;
    if len == 0 {
        return b"";
    }
    let start = file.symbols[file.first_global + row].st_name as usize;
    file.strtab.get(start..start + len).unwrap_or(b"")
}

/// The order-free facts a plain name's references contribute, folded in
/// input order by the name's shard.
#[derive(Clone, Copy)]
pub struct Fact {
    /// The first strong reference's position, or `NO_POSITION`.
    pub strong: u64,
    /// The first reference's `(position << 4) | type`, or `NO_POSITION`.
    pub first: u64,
    /// GNU: the first typed reference's `(position << 4) | type`.
    pub typed: u64,
    /// The strictest reference visibility, as `strength`.
    pub visibility: u8,
}

pub const NO_POSITION: u64 = u64::MAX;

pub const NO_FACT: Fact = Fact { strong: NO_POSITION, first: NO_POSITION, typed: NO_POSITION, visibility: 0 };
/// One row of a replayed name.
pub struct Occurrence {
    pub global: u32,
    pub file: u32,
    pub row: u32,
}

/// What a replayed name contributes to `ResolveMid`.
pub struct Replayed<'link> {
    pub global: Global<'link>,
    pub errors: Vec<bald_args_diagnostics::ResolveError>,
    pub history: Vec<PositionalHistory>,
    pub tls_candidate: bool,
    pub saw_common: bool,
}

#[inline]
pub fn strength(visibility: u8) -> u8 {
    match visibility {
        1 => 3,
        2 => 2,
        3 => 1,
        _ => 0,
    }
}

#[inline]
pub fn visibility_of(strength: u8) -> u8 {
    match strength {
        3 => 1,
        2 => 2,
        1 => 3,
        _ => 0,
    }
}

/// A plain name's global: its one definition, and its references' facts as
/// the walk would have folded them in input order.
#[allow(clippy::too_many_arguments)]
#[inline]
pub fn plain(
    g: &mut Global<'_>,
    files: &[FileRef<'_>],
    file_idx: usize,
    row: usize,
    global: u32,
    fact: &Fact,
    lld: bool,
    demands: &mut Vec<PositionalHistory>,
) {
    let file = files[file_idx];
    let symbol_idx = file.first_global + row;
    let symbol = &file.symbols[symbol_idx];
    let at = (file_idx, symbol_idx, position(file_idx, row));
    plain_of(g, at, (symbol.binding() == STB_WEAK, symbol.st_other), global, fact, lld, demands);
}

/// `plain` from the definition's place (`(file, symbol, position)`) and
/// its binding and `st_other` alone, for callers that read them earlier.
#[allow(clippy::too_many_arguments)]
#[inline]
pub fn plain_of(
    g: &mut Global<'_>,
    (file_idx, symbol_idx, def_at): (usize, usize, u64),
    (weak, other): (bool, u8),
    global: u32,
    fact: &Fact,
    lld: bool,
    demands: &mut Vec<PositionalHistory>,
) {
    g.set_def(Definition::Section(InputSymbolId::from_usize_unchecked(file_idx, symbol_idx)));
    g.set_rank(if weak { RANK_WEAK } else { RANK_STRONG });
    g.set_visibility(other & 3);
    if fact.visibility != 0 {
        g.set_visibility(visibility_of(strength(other & 3).max(fact.visibility)));
    }
    if fact.first == NO_POSITION {
        return;
    }
    let first = fact.first;
    let strong = (fact.strong != NO_POSITION).then_some(fact.strong);
    if let Some(at) = strong {
        let first = FileId::from_u32((at >> ROW_BITS) as u32);
        if at < def_at {
            demands.push(PositionalHistory::Demand { global: GlobalId::from_u32(global), file: first });
        }
        g.set_strong_ref(Some(StrongReference::File(first)));
    }
    let visibility = strength(other & 3).max(fact.visibility);
    g.set_visibility(visibility_of(visibility));
    g.set_tls(g.tls() | TLS_PLAIN_REFERENCE);
    let typed = if lld { Some(first) } else { (fact.typed != NO_POSITION).then_some(fact.typed) };
    if let Some(typed) = typed {
        g.set_unresolved_type((typed & 15) as u8);
    }
}

