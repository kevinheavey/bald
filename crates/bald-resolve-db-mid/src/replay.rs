//! The shard walk's per-occurrence rules, replayed over one flagged name's
//! occurrences in input order (a port of `bald_resolve_shards`' walk body
//! without `--wrap`, which this path does not take).
use crate::{Occurrence, Replayed, dropped, excludes, row_name};
use bald_elf_types::{EM_AARCH64, EM_RISCV, SHF_EXCLUDE, SHF_TLS, STB_GNU_UNIQUE, STB_WEAK, STT_NOTYPE, STT_TLS};
use bald_global_record::{
    Definition, LostCopy, PositionalHistory, RANK_COMMON, RANK_STRONG, RANK_UNDEF, RANK_WEAK, StrongReference,
    TLS_COMMON, TLS_PLAIN_REFERENCE, TLS_REFERENCE, UniqueState, merge_visibility,
};
use bald_global_table::{Global, GlobalMut, GlobalRef};
use bald_input_types::{FileId, FileRef, GlobalId, InputSymbolId};
use bald_resolve_shard_state::undefined::{Declaration, UndefinedTypes};
use bald_resolve_shards::ResolvePolicy;

pub(crate) fn replay<'link>(
    files: &[FileRef<'link>],
    discarded: &[Option<Vec<bool>>],
    policy: &ResolvePolicy<'_>,
    occurrences: &[Occurrence],
) -> Replayed<'link> {
    let lld = policy.lld_duplicates;
    let allow_multiple_def = policy.allow_multiple_def;
    let global_id = occurrences[0].global;
    let first = &occurrences[0];
    let mut g = Global::undefined(row_name(files[first.file as usize], first.row as usize));
    let mut errors = Vec::new();
    let mut history = Vec::new();
    let mut touched = false;
    let mut saw_common = false;
    let mut undefined_types = UndefinedTypes::default();
    let displaced =
        |history: &mut Vec<PositionalHistory>, g: GlobalRef<'_, '_>| record_displaced(history, g, global_id);
    for occurrence in occurrences {
        let file_idx = occurrence.file as usize;
        let obj = files[file_idx];
        let sym_idx = obj.first_global + occurrence.row as usize;
        let sym = &obj.symbols[sym_idx];
        let comdat_mask = discarded.get(file_idx).and_then(Option::as_deref);
        let excluded = excludes(obj, policy.relocatable, lld)
            && obj
                .sym_real_section(sym_idx)
                .is_some_and(|section| obj.sections[section.index()].sh_flags & SHF_EXCLUDE != 0);
        if sym.st_other & 0x80 != 0 && matches!(obj.e_machine, EM_AARCH64 | EM_RISCV) {
            g.set_variant_cc(true);
        }
        let discarded_copy = excluded || dropped(obj, sym_idx, comdat_mask, false);
        let visibility = sym.st_other & 0x3;
        if visibility != 0
            && !(!lld
                && !discarded_copy
                && (allow_multiple_def || same_absolute(files, g.def(), obj, sym_idx, false))
                && g.rank() == RANK_STRONG
                && !sym.is_undef()
                && !sym.is_common()
                && sym.binding() != STB_WEAK)
        {
            g.set_visibility(merge_visibility(g.visibility(), visibility));
        }
        if sym.is_undef() {
            let declaration = Declaration {
                file: FileId::from_usize_unchecked(file_idx),
                symbol_type: sym.sym_type(),
                weak: sym.binding() == STB_WEAK,
            };
            if declaration.symbol_type == STT_NOTYPE && g.strong_ref().is_some() && g.tls() & TLS_PLAIN_REFERENCE != 0 {
                continue;
            }
            if declaration.symbol_type == STT_TLS {
                g.set_tls(g.tls() | TLS_REFERENCE);
                touched = true;
            } else {
                g.set_tls(g.tls() | TLS_PLAIN_REFERENCE);
            }
            undefined_types.observe(lld, 0, GlobalMut::of(&mut g), declaration);
            continue;
        }
        if excluded && sym.binding() == STB_WEAK {
            if lld || g.strong_ref().is_none() {
                g.set_lost_copy(LostCopy::Weak);
            }
            continue;
        }
        if discarded_copy {
            if g.lost_copy() == LostCopy::None {
                g.set_lost_copy(LostCopy::Strong);
            }
            if sym.binding() == STB_WEAK {
                g.set_lost_copy(LostCopy::Weak);
            } else if (lld || excluded) && g.strong_ref().is_none() {
                g.set_strong_ref(Some(StrongReference::File(FileId::from_usize_unchecked(file_idx))));
                g.set_unresolved_type(sym.sym_type());
            }
            if lld && sym.binding() == STB_GNU_UNIQUE {
                g.set_lost_copy(LostCopy::Unique);
            }
            if g.unresolved_type() == STT_NOTYPE {
                g.set_unresolved_type(sym.sym_type());
            }
            continue;
        }
        if sym.sym_type() == STT_TLS || g.tls() & TLS_REFERENCE != 0 {
            touched |= record_tls_definition(files, file_idx, sym_idx, GlobalMut::of(&mut g));
        }
        if sym.is_common() {
            saw_common = true;
            match g.rank() {
                RANK_STRONG => {}
                RANK_WEAK if g.unique() == UniqueState::SELECTED => {}
                RANK_COMMON => {
                    if let Definition::Common { size, align } = g.def() {
                        g.set_def(Definition::Common {
                            size: size.max(sym.st_size),
                            align: align.max(common_align(sym.st_value)),
                        });
                    }
                }
                _ => {
                    displaced(&mut history, GlobalRef::of(&g));
                    g.set_def(Definition::Common { size: sym.st_size, align: common_align(sym.st_value) });
                    g.set_unresolved_type(sym.sym_type());
                    g.set_rank(RANK_COMMON);
                }
            }
            continue;
        }
        let collision = bald_resolve_binding::select(
            GlobalMut::of(&mut g),
            InputSymbolId::from_usize_unchecked(file_idx, sym_idx),
            sym.binding(),
            bald_resolve_binding::DefinitionPolicy { lld_duplicates: lld, allow_multiple_def },
            obj.origin.extraction_order() != 0,
            |previous| obj.origin.loaded_before(files[previous.file.index()].origin),
            |old| displaced(&mut history, old),
        );
        let Some(bald_resolve_binding::Collision { previous_unique }) = collision else {
            continue;
        };
        if just_section(obj, sym_idx)
            || matches!(g.def(), Definition::Section(previous) if just_section(files[previous.file.index()], previous.sym.index()))
            || same_absolute(files, g.def(), obj, sym_idx, lld)
            || lld && bald_resolve_shard_state::glibc_thunk_duplicate(files, g.def(), &obj, sym_idx)
        {
            continue;
        }
        let prev = if previous_unique && g.unique().is_lost() {
            g.unique().lost_file().map_or_else(|| unique_source(files, discarded, occurrences), |file| files[file].name)
        } else {
            g.def().section().map_or("<internal>", |r| files[r.file.index()].name)
        };
        let report = format!(
            "duplicate symbol: {}\n>>> defined in {}\n>>> defined in {}",
            bald_args_diagnostics::symbol_name(g.name(), policy.demangle, lld),
            prev,
            obj.name
        );
        if let Some(diagnostics) = policy.duplicate_warnings {
            let _ = bald_elf_error_policy::report(Some(diagnostics), lld, anyhow::Error::msg(report));
        } else {
            errors.push(bald_args_diagnostics::ResolveError::new(
                bald_args_diagnostics::ResolveErrorKind::Duplicate,
                report,
            ));
        }
    }
    let both = TLS_REFERENCE | TLS_PLAIN_REFERENCE; // undefined: only when they disagree (Mold #1788)
    let tls_candidate = touched && (g.rank() != RANK_UNDEF || g.tls() & both == both);
    Replayed { global: g, errors, history, tls_candidate, saw_common }
}

/// The first file with a kept UNIQUE definition of this name.
#[cold]
fn unique_source<'a>(files: &[FileRef<'a>], discarded: &[Option<Vec<bool>>], occurrences: &[Occurrence]) -> &'a str {
    occurrences
        .iter()
        .find(|occurrence| {
            let obj = files[occurrence.file as usize];
            let sym_idx = obj.first_global + occurrence.row as usize;
            let sym = &obj.symbols[sym_idx];
            sym.binding() == STB_GNU_UNIQUE
                && !sym.is_undef()
                && !sym.is_common()
                && !dropped(obj, sym_idx, discarded.get(occurrence.file as usize).and_then(Option::as_deref), false)
        })
        .map_or("<internal>", |occurrence| files[occurrence.file as usize].name)
}

fn record_displaced(history: &mut Vec<PositionalHistory>, g: GlobalRef<'_, '_>, global: u32) {
    let global = GlobalId::from_u32(global);
    match g.rank() {
        RANK_UNDEF => {
            if let Some(StrongReference::File(file)) = g.strong_ref() {
                history.push(PositionalHistory::Demand { global, file });
            }
        }
        RANK_WEAK => {
            let Definition::Section(definition) = g.def() else { unreachable!("weak winner is a section definition") };
            history.push(PositionalHistory::WeakDefinition { global, file: definition.file });
        }
        RANK_COMMON => history.push(PositionalHistory::CommonDefinition { global, copy_alignment: 0 }),
        _ => {}
    }
}

fn common_align(value: u64) -> u64 {
    value.max(1).checked_next_power_of_two().unwrap_or(1 << 63)
}

fn same_absolute(files: &[FileRef<'_>], previous: Definition, file: FileRef<'_>, symbol: usize, lld: bool) -> bool {
    let Definition::Section(previous) = previous else {
        return false;
    };
    let previous = &files[previous.file.index()].symbols[previous.sym.index()];
    let symbol = &file.symbols[symbol];
    previous.is_abs() && symbol.is_abs() && previous.st_value == symbol.st_value && !(lld && symbol.st_value == 0)
}

/// Returns whether the walk would list the name as a TLS candidate.
fn record_tls_definition(files: &[FileRef<'_>], file: usize, symbol: usize, mut global: GlobalMut<'_, '_>) -> bool {
    let plain_common = matches!(global.def(), Definition::Common { .. }) && global.tls() & TLS_COMMON == 0;
    if files[file].symbols[symbol].is_common() {
        if files[file].symbols[symbol].sym_type() == STT_TLS {
            global.set_tls(global.tls() | TLS_REFERENCE | TLS_COMMON);
            if plain_common {
                global.set_tls(global.tls() | TLS_PLAIN_REFERENCE);
            }
        } else {
            global.set_tls(global.tls() | TLS_PLAIN_REFERENCE);
        }
        return true;
    }
    let is_tls = |file: FileRef<'_>, index: usize| {
        let symbol = &file.symbols[index];
        symbol.sym_type() == STT_TLS
            || (symbol.sym_type() == STT_NOTYPE
                && file
                    .sym_real_section(index)
                    .is_some_and(|section| file.sections[section.index()].sh_flags & SHF_TLS != 0))
    };
    if is_tls(files[file], symbol) {
        global.set_tls(global.tls() | TLS_REFERENCE);
        let plain = match global.def() {
            Definition::Section(previous) => !is_tls(files[previous.file.index()], previous.sym.index()),
            Definition::Common { .. } => plain_common,
            Definition::LinkerDefined
            | Definition::Absolute { .. }
            | Definition::WeakUndef
            | Definition::DeferredUndef
            | Definition::Dynamic { .. }
            | Definition::DiscardedCommon { .. } => false,
        };
        if plain {
            global.set_tls(global.tls() | TLS_PLAIN_REFERENCE);
        }
        true
    } else {
        global.set_tls(global.tls() | TLS_PLAIN_REFERENCE);
        false
    }
}

fn just_section(file: FileRef<'_>, symbol: usize) -> bool {
    symbol
        .checked_sub(file.first_global)
        .and_then(|global| file.gsym_meta_all().get(global))
        .is_some_and(|meta| meta.flags & bald_input_types::GsymMeta::JUST_SYMBOLS_SECTION != 0)
}
