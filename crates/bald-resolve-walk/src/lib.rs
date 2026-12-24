//! One shard's walk over the symbols of its names.
use bald_elf_types::{STB_WEAK, STT_NOTYPE, STT_TLS};
use bald_input_types::{FileId, FileRef, InputSymbolId};
use bald_resolve_binding::{Collision, DefinitionPolicy, Displaced};
use bald_resolve_shard_state::undefined::{Declaration, UndefinedTypes};
use bald_resolve_shard_state::{ShardGlobalId, UnrebasedPositionalHistory};
use bald_resolve_types::{
    Definition, Global, RANK_COMMON, RANK_STRONG, StrongReference, TLS_REFERENCE, merge_visibility,
};

pub mod region;

/// What every shard reads.
pub struct Inputs<'a, 'link> {
    pub files: &'a [FileRef<'link>],
    /// For each file, the sections that it lost to other COMDAT groups.
    pub discarded: &'a [Option<Vec<bool>>],
    pub policy: DefinitionPolicy,
}

/// The symbols of one shard and the globals of their names.
pub trait Table<'link> {
    /// Go to a file, and say where its symbols are in its list.
    fn enter(&mut self, file: usize) -> (usize, usize);
    /// Whether the file has sections that the linker leaves out (SHF_EXCLUDE).
    fn excludes(&self, file: usize) -> bool;
    /// Number the symbol at this position. The walk takes each position once, in order.
    fn number(&mut self, file: usize, at: usize) -> Occurrence;
    /// The global of its name.
    fn global(&mut self, file: usize, at: usize, id: ShardGlobalId) -> &mut Global<'link>;
}

/// One global symbol of a file.
#[derive(Clone, Copy)]
pub struct Occurrence {
    pub symbol: usize,
    /// The number of its name in the shard.
    pub id: ShardGlobalId,
    /// --wrap gave it another name.
    pub wrapped: bool,
}

/// Hears of each second definition.
pub trait Report<'link> {
    fn report(&mut self, global: &Global<'link>, file: usize, symbol: usize, collision: Collision);
}

/// Visit every symbol of one shard in (file, symbol) order and give each to
/// the global of its name.
#[inline(always)]
pub fn walk_shard<'link, T: Table<'link>, R: Report<'link>>(
    inputs: &Inputs<'_, '_>,
    table: &mut T,
    sections: &mut [u32],
    notes: &mut ShardNotes,
    clashes: &mut R,
) {
    for file in 0..inputs.files.len() {
        walk_file(inputs, file, table, sections, notes, clashes);
    }
}

/// The same for one file.
#[inline(always)]
fn walk_file<'link, T: Table<'link>, R: Report<'link>>(
    inputs: &Inputs<'_, '_>,
    file: usize,
    table: &mut T,
    sections: &mut [u32],
    notes: &mut ShardNotes,
    clashes: &mut R,
) {
    let (start, end) = table.enter(file);
    if start == end {
        return;
    }
    let (obj, mask) = (inputs.files[file], inputs.discarded[file].as_deref());
    let excludes = table.excludes(file);
    for at in start..end {
        visit(inputs, (file, obj), at, (mask, excludes), table, sections, notes, clashes);
    }
}

/// The same for one symbol.
#[inline(always)]
#[expect(clippy::too_many_arguments, reason = "The loop keeps these in registers")]
fn visit<'link, T: Table<'link>, R: Report<'link>>(
    inputs: &Inputs<'_, '_>,
    (file, obj): (usize, FileRef<'_>),
    at: usize,
    (mask, excludes): (Option<&[bool]>, bool),
    table: &mut T,
    sections: &mut [u32],
    notes: &mut ShardNotes,
    clashes: &mut R,
) {
    let Occurrence { symbol, id, wrapped } = table.number(file, at);
    let g = table.global(file, at, id);
    let collision = resolve_symbol(
        inputs.files,
        inputs.policy,
        (file, obj),
        symbol,
        mask,
        excludes,
        wrapped,
        g,
        id,
        sections,
        notes,
    );
    if let Some(collision) = collision {
        clashes.report(g, file, symbol, collision);
    }
}

/// What the walk of a shard notes besides its globals.
#[derive(Default)]
pub struct ShardNotes {
    pub undefined_types: UndefinedTypes,
    pub tls_touched: Vec<u32>,
    pub positional_history: Vec<UnrebasedPositionalHistory>,
    pub saw_common: bool,
}

/// Take one symbol of a file into account for its name. `mask` marks the
/// sections that the file lost to other COMDAT groups.
// The per-symbol loop needs this inlined.
#[inline(always)]
#[expect(clippy::too_many_arguments, reason = "The loop keeps these in registers")]
fn resolve_symbol(
    files: &[FileRef<'_>],
    policy: bald_resolve_binding::DefinitionPolicy,
    (file_idx, obj): (usize, FileRef<'_>),
    sym_idx: usize,
    mask: Option<&[bool]>,
    excludes: bool,
    wrapped: bool,
    g: &mut Global<'_>,
    gidx: ShardGlobalId,
    sections: &mut [u32],
    notes: &mut ShardNotes,
) -> Option<bald_resolve_binding::Collision> {
    let bald_resolve_binding::DefinitionPolicy { lld_duplicates, allow_multiple_def } = policy;
    let sym = &obj.symbols[sym_idx];
    let excluded = excludes
        && obj
            .sym_real_section(sym_idx)
            .is_some_and(|section| obj.sections[section.index()].sh_flags & bald_elf_types::SHF_EXCLUDE != 0);
    if sym.st_other & 0x80 != 0 && matches!(obj.e_machine, bald_elf_types::EM_AARCH64 | bald_elf_types::EM_RISCV) {
        g.variant_cc = true;
    }

    // Visibility is independent of binding strength. Even a
    // weak declaration can constrain a strong definition,
    // regardless of which one appears first.
    let discarded_copy =
        excluded || mask.is_some_and(|mask| obj.sym_real_section(sym_idx).is_some_and(|x| mask[x.index()]));
    let visibility = if lld_duplicates && wrapped { 0 } else { sym.st_other & 0x3 };
    // Incoming DEFAULT cannot relax an existing constraint,
    // and is by far the common case. Keep both the Global
    // load and the merge work off that hot path.
    if visibility != 0
        && !(!lld_duplicates
            && !discarded_copy
            && (allow_multiple_def || same_absolute(files, g.def, obj, sym_idx, false))
            && g.rank == RANK_STRONG
            && !sym.is_undef()
            && !sym.is_common()
            && sym.binding() != STB_WEAK)
    {
        g.visibility = merge_visibility(g.visibility, visibility);
    }

    if sym.is_undef() {
        bald_resolve_binding::observe_reference(
            lld_duplicates,
            &mut notes.undefined_types,
            gidx,
            g,
            Declaration {
                file: FileId::from_usize_unchecked(file_idx),
                symbol_type: sym.sym_type(),
                weak: sym.binding() == STB_WEAK,
            },
            &mut notes.tls_touched,
        );
        return None;
    }

    // A definition inside a discarded COMDAT group section does
    // not exist for resolution purposes; the winning group's
    // copy (identical by the ODR) defines the symbol instead.
    if excluded && sym.binding() == STB_WEAK {
        if lld_duplicates || g.strong_ref().is_none() {
            g.lost_copy = bald_resolve_types::LostCopy::Weak;
        }
        return None;
    }
    // Defined symbols can carry references too: overriding
    // a weak definition must not change its addressing model.
    // GNU ld and LLD compare a losing copy's TLS type with the winner's too.
    // Ordinary definitions keep TLS bookkeeping off this path.
    if sym.sym_type() == STT_TLS || g.tls & TLS_REFERENCE != 0 {
        bald_resolve_shard_state::tls::record_definition(files, obj, sym_idx, g, gidx, &mut notes.tls_touched);
    }
    if discarded_copy {
        // If the winning group does not define it too (an ODR
        // violation), this file's own references are left
        // pointing at nothing: count the lost definition as a
        // reference, so an unresolved name is an error rather
        // than a silent zero, as with ld, lld and mold. A
        // weak copy is only a weak reference: GNU ld and lld
        // bind other weak references to zero. Its own file's
        // references are still refused, as GNU ld refuses
        // them when the group lost to an LTO object that
        // internalized the name.
        if g.lost_copy == bald_resolve_types::LostCopy::None {
            g.lost_copy = bald_resolve_types::LostCopy::Strong;
        }
        if sym.binding() == STB_WEAK {
            g.lost_copy = bald_resolve_types::LostCopy::Weak;
        } else if (lld_duplicates || excluded) && g.strong_ref().is_none() {
            g.set_strong_ref(Some(StrongReference::File(FileId::from_usize_unchecked(file_idx))));
            g.set_unresolved_type(sym.sym_type());
        }
        if lld_duplicates && sym.binding() == bald_elf_types::STB_GNU_UNIQUE {
            g.lost_copy = bald_resolve_types::LostCopy::Unique;
        }
        if g.unresolved_type() == STT_NOTYPE {
            g.set_unresolved_type(sym.sym_type());
        }
        return None;
    }

    // What this definition displaces if it wins.
    let previous = Displaced::previous(g);
    if sym.is_common() {
        notes.saw_common = true;
        let tentative = g.rank == RANK_COMMON;
        bald_resolve_binding::select_common_with_sections(
            g,
            sym.st_size,
            sym.st_value,
            sym.sym_type(),
            sections,
            gidx.index(),
            |_| (),
        );
        if !tentative && g.rank == RANK_COMMON {
            record_displaced(&mut notes.positional_history, previous, gidx);
        }
        return None;
    }

    let source = InputSymbolId::from_usize_unchecked(file_idx, sym_idx);
    let collision = bald_resolve_binding::select(
        g,
        source,
        sym.binding(),
        policy,
        obj.origin.extraction_order() != 0,
        |previous| obj.origin.loaded_before(files[previous.file.index()].origin),
        |_| (),
    );
    if matches!(g.def, Definition::Section(selected) if selected == source) {
        record_displaced(&mut notes.positional_history, previous, gidx);
        // The symbol is at hand: note the section a selection took.
        if let Some(slot) = sections.get_mut(gidx.index()) {
            *slot = obj.sym_real_section(sym_idx).map_or(0, |section| section.get() + 1);
        }
    }
    collision
}

/// A second definition of an absolute symbol with the same value is not a
/// duplicate: GNU ld ignores it as harmless, and lld does so for a non-zero
/// value (its check reads a zero offset as "no offset"). Both keep the first.
/// Only a strong/strong collision reaches this.
#[cold]
#[inline(never)]
fn same_absolute(files: &[FileRef<'_>], previous: Definition, file: FileRef<'_>, symbol: usize, lld: bool) -> bool {
    let Definition::Section(previous) = previous else {
        return false;
    };
    let previous = &files[previous.file.index()].symbols[previous.sym.index()];
    let symbol = &file.symbols[symbol];
    previous.is_abs() && symbol.is_abs() && previous.st_value == symbol.st_value && !(lld && symbol.st_value == 0)
}

/// Record only the positional evidence selected by the binding transition.
fn record_displaced(history: &mut Vec<UnrebasedPositionalHistory>, event: Option<Displaced>, global: ShardGlobalId) {
    let Some(event) = event else { return };
    history.push(match event {
        Displaced::Demand(file) => UnrebasedPositionalHistory::Demand { global, file },
        Displaced::WeakDefinition(file) => UnrebasedPositionalHistory::WeakDefinition { global, file },
        Displaced::CommonDefinition => UnrebasedPositionalHistory::CommonDefinition { global },
    });
}
