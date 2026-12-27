//! Symbol types, visibility and section provenance of script assignments.
//! GNU also inherits metadata for assignments inside section bodies.
//!
//! GNU ld copies the type of the one defined symbol an assignment's
//! expression names (`ldexp.c`'s `assign_src`: `x = f + 1` is FUNC when `f`
//! is, `x = f - g` NOTYPE), and leaves the section to its evaluation, which
//! bald's script evaluator already follows. ld.lld copies a type only for a
//! bare symbol (`x = f`), and an expression is relative to the section of
//! the symbol it adds to (`f + 1`, `16 + f`), absolute for a difference of
//! two such symbols or a number.

mod condition;
pub mod offsets;
pub mod snapshots;
mod visibility;

use bald_elf_types::{STT_NOTYPE, STT_OBJECT};
use bald_input_types::{FileRef, GlobalId};
use bald_resolve_types::{Definition, Resolution, ScriptSection, ScriptSymbol};
use bald_script_expr::Expr;
use bald_script_operators::BinOp;
use bald_script_sections::Sections;
use bald_script_type_choices::native::{Native, NativeTypes};
use rustc_hash::{FxHashMap, FxHashSet};

enum Typing<'a> {
    Gnu,
    Lld,
    // Assignment IDs are needed only when replaying the choices LLVM made.
    LldWithChoices { choices: &'a bald_script_type_choices::Choices, ids: Vec<bald_script_expr::AssignId> },
}

/// Assignments with inherited metadata, ascending by global.
pub fn script_symbols(
    script: &Sections,
    files: &[FileRef<'_>],
    resolution: &mut Resolution<'_>,
    ld_lld: bool,
) -> Vec<ScriptSymbol> {
    let typing = if ld_lld {
        bald_script_type_choices::prime(script, files, resolution);
        Typing::Lld
    } else {
        Typing::Gnu
    };
    script_symbols_observed(script, files, resolution, typing)
}

pub fn apply_choices(
    script: &Sections,
    files: &[FileRef<'_>],
    resolution: &mut Resolution<'_>,
    choices: &bald_script_type_choices::Choices,
) {
    let typing = Typing::LldWithChoices { choices, ids: Vec::new() };
    let observed = script_symbols_observed(script, files, resolution, typing);
    for symbol in observed {
        match resolution.script_symbols.binary_search_by_key(&symbol.global, |symbol| symbol.global) {
            Ok(index) => resolution.script_symbols[index] = symbol,
            Err(index) => resolution.script_symbols.insert(index, symbol),
        }
    }
}

#[expect(clippy::wildcard_enum_match_arm)]
fn script_symbols_observed(
    script: &Sections,
    files: &[FileRef<'_>],
    resolution: &mut Resolution<'_>,
    mut typing: Typing<'_>,
) -> Vec<ScriptSymbol> {
    let effective = bald_script_type_choices::active_provides(script, resolution);
    let mut assigned: Vec<(&[u8], &Expr)> = Vec::new();
    let ld_lld = !matches!(typing, Typing::Gnu);
    let mut last: FxHashMap<&[u8], usize> = FxHashMap::default();
    for assign in script.symbol_assignments() {
        if !assign.provide || effective.contains(&assign.id) {
            last.insert(&assign.name, assigned.len());
            assigned.push((&assign.name, &assign.expr));
            if let Typing::LldWithChoices { ids, .. } = &mut typing {
                ids.push(assign.id);
            }
        }
    }
    let types =
        assignment_types(&assigned, &last, files, resolution, &typing, &|name| script.overrides().segment(name));
    let mut symbols = Vec::new();
    let alias_values = std::cell::OnceCell::new();
    // GNU PPC64 ELFv2 calls keep the copied function's entry even if its alias is reassigned.
    let elfv2 = |f: &FileRef<'_>| f.e_machine == bald_elf_types::EM_PPC64 && (!f.big_endian || f.e_flags & 3 == 2);
    let track_entries = !ld_lld && assigned.len() != last.len() && files.first().is_some_and(elfv2);
    let mut earlier = FxHashMap::default();
    for (index, &(name, expr)) in assigned.iter().enumerate() {
        let Some(global) = resolution.lookup_idx(name) else { continue };
        if !matches!(resolution.globals[global.index()].def, Definition::LinkerDefined) {
            continue;
        }
        if name == b"_DYNAMIC" {
            resolution.globals[global.index()].visibility = 2;
        }
        let section = if ld_lld {
            match lld_base(expr, name, resolution, files) {
                Base::Relative(global) => ScriptSection::RelativeTo(global),
                Base::Absolute => ScriptSection::Absolute,
                Base::Unknown => ScriptSection::Evaluated,
            }
        } else {
            ScriptSection::Evaluated
        };
        let (sym_type, visibility, thumb) = types[index];
        if !ld_lld && last[name] == index {
            earlier.remove(&global);
            let symbol = &mut resolution.globals[global.index()];
            symbol.visibility = bald_resolve_types::merge_visibility(symbol.visibility(), visibility);
        }
        let emit = last[name] == index
            && (sym_type != STT_NOTYPE
                || section != ScriptSection::Evaluated
                || matches!(typing, Typing::LldWithChoices { .. })
                || matches!(expr, Expr::Sym(target) if target != name));
        if emit || track_entries && last[name] != index {
            let mut value = expr;
            let alias = loop {
                match value {
                    Expr::Sym(target) if target != name => {
                        let Some(id) = resolution.lookup_idx(target) else { break None };
                        break earlier.get(&id).copied().unwrap_or(Some(id));
                    }
                    Expr::Cond(c, a, b) if !ld_lld => {
                        let assignments = alias_values
                            .get_or_init(|| condition::Assignments::new(&assigned, files, resolution, false));
                        let defined = |name: &[u8]| assignments.defined(name, index, resolution);
                        let assigned = |name: &[u8]| assignments.value(name, index);
                        value = match condition::value(c, files, resolution, &defined, &assigned, false) {
                            Some(0) => b,
                            Some(_) => a,
                            None => break None,
                        };
                    }
                    _ => break None,
                }
            };
            if emit {
                symbols.push(ScriptSymbol { global, sym_type, section, alias, thumb });
            } else {
                earlier.insert(global, alias);
            }
        }
    }
    // DEFINED sees command-line aliases before script assignments. Inherit
    // their metadata separately, letting script overrides win.
    if !resolution.linker_aliases.is_empty() && !symbols.is_empty() {
        let scripted: FxHashSet<_> = script.symbols().into_iter().map(|(name, ..)| name).collect();
        let mut inherited: FxHashMap<_, _> =
            symbols.iter().map(|symbol| (resolution.globals[symbol.global.index()].name(), *symbol)).collect();
        for &(alias, target) in &resolution.linker_aliases {
            if scripted.contains(alias) {
                continue;
            }
            if let Some(mut symbol) = inherited.get(target).copied()
                && let Some(global) = resolution.lookup_idx(alias)
                && matches!(resolution.globals[global.index()].def, Definition::LinkerDefined)
            {
                symbol.global = global;
                inherited.insert(alias, symbol);
                symbols.push(symbol);
            }
        }
    }
    symbols.sort_unstable_by_key(|symbol| symbol.global);
    symbols.dedup_by_key(|symbol| symbol.global);
    symbols
}

#[derive(Clone, Copy)]
enum TypeSource {
    Value((u8, u8, bool)),
    Assignment(usize, u8),
}

/// Metadata follows assignment dependencies, not text order: a forward TLS alias
/// must already be TLS when its value is made relative to the TLS segment.
/// Each node copies one type or supplies a constant. Resolve that graph once,
/// iteratively, so long chains take linear work and no recursive stack.
fn assignment_types(
    assigned: &[(&[u8], &Expr)],
    last: &FxHashMap<&[u8], usize>,
    files: &[FileRef<'_>],
    resolution: &Resolution<'_>,
    typing: &Typing<'_>,
    segment: &dyn Fn(&str) -> Option<u64>,
) -> Vec<(u8, u8, bool)> {
    let (ld_lld, choices) = match typing {
        Typing::Gnu => (false, None),
        Typing::Lld => (true, None),
        Typing::LldWithChoices { choices, ids } => (true, Some((*choices, ids.as_slice()))),
    };
    let condition_values = std::cell::OnceCell::new();
    // The names with an assignment that doesn't read the name's own value.
    let replaced = std::cell::LazyCell::new(|| {
        let assignments = assigned.iter().filter(|(name, expr)| !expr.reads_value(name));
        assignments.map(|&(name, _)| name).collect::<FxHashSet<_>>()
    });
    let mut previous = (assigned.len() != last.len()).then(FxHashMap::default);
    let mut nondefault_history = false;
    let mut sources = Vec::with_capacity(assigned.len());
    let mut native_types = NativeTypes::default();
    let original_type =
        |name: &[u8]| match resolution.lookup_idx(name).and_then(|id| resolution.original_script_defs.get(&id)) {
            Some(Definition::Section(r)) => files[r.file.index()].symbols[r.sym.index()].sym_type(),
            Some(Definition::Common { .. } | Definition::DiscardedCommon { .. }) => STT_OBJECT,
            Some(Definition::Absolute { sym_type, .. } | Definition::Dynamic { sym_type, .. }) => *sym_type,
            _ => STT_NOTYPE,
        };
    for (index, &(name, expr)) in assigned.iter().enumerate() {
        let source = |name: &[u8]| {
            Some(match native_types.get(name, files, resolution)? {
                Native::Value((kind, visibility)) => {
                    let thumb = !ld_lld
                        && files.first().is_some_and(|f| f.e_machine == bald_elf_types::EM_ARM)
                        && resolution.lookup(name).is_some_and(|g| {
                            g.def.section().is_some_and(|r| {
                                let file = &files[r.file.index()];
                                file.e_machine == bald_elf_types::EM_ARM
                                    && file.symbols[r.sym.index()].st_value & 1 != 0
                                    && kind == bald_elf_types::STT_FUNC
                            })
                        });
                    TypeSource::Value((kind, visibility, thumb))
                }
                // GNU ld runs an assignment that reads its own name only in
                // its final phase: until then the name keeps its input's type.
                Native::Script(visibility)
                    if !ld_lld
                        && previous.as_ref().is_none_or(|previous| !previous.contains_key(name))
                        && last.get(name).is_some_and(|&last| last >= index)
                        && !replaced.contains(name) =>
                {
                    TypeSource::Value((original_type(name), visibility, false))
                }
                Native::Script(visibility) => previous
                    .as_ref()
                    .and_then(|previous| previous.get(name))
                    .or_else(|| last.get(name))
                    .copied()
                    .map_or(TypeSource::Value((STT_NOTYPE, visibility, false)), |index| {
                        TypeSource::Assignment(index, visibility)
                    }),
            })
        };
        let defined = |name: &[u8]| {
            if let Some(&last) = last.get(name) {
                return previous.as_ref().is_some_and(|p| p.contains_key(name)) || last < index;
            }
            resolution
                .lookup(name)
                .is_some_and(|global| !matches!(global.def, Definition::WeakUndef | Definition::DeferredUndef))
        };
        let value = |name: &[u8]| {
            condition_values
                .get_or_init(|| condition::Assignments::new(assigned, files, resolution, ld_lld))
                .value(name, index)
        };
        let condition = |expr: &Expr| condition::value(expr, files, resolution, &defined, &value, ld_lld);
        let kind = if ld_lld {
            choices
                .and_then(|(choices, ids)| choices.get(&ids[index]))
                .map_or_else(
                    || lld_value_symbol(expr, &condition, segment),
                    |name| name.as_ref().map(|name| name.as_bytes()),
                )
                .and_then(source)
                .unwrap_or(TypeSource::Value((STT_NOTYPE, 0, false)))
        } else {
            let mut named = Vec::new();
            symbols_named(expr, &mut named, &condition);
            let mut defined = named.into_iter().filter_map(source);
            match (defined.next(), defined.next()) {
                (Some(source), None) => source,
                // Without one source symbol (a number or a multi-symbol
                // expression), GNU retains the previously assigned type.
                _ => previous.as_ref().and_then(|previous| previous.get(name)).copied().map_or_else(
                    || TypeSource::Value((original_type(name), 0, false)),
                    |index| TypeSource::Assignment(index, 0),
                ),
            }
        };
        sources.push(kind);
        if let Some(previous) = &mut previous {
            previous.insert(name, index);
            if !ld_lld {
                nondefault_history |= match kind {
                    TypeSource::Value((_, visibility, _)) | TypeSource::Assignment(_, visibility) => visibility != 0,
                };
            }
        }
    }
    // Type follows the selected source; visibility also retains constraints
    // from earlier assignments of the same name. Keep the extra graph off
    // unique-assignment, default-visibility and LLD paths.
    let history = nondefault_history.then(|| visibility::inherit(assigned, &sources, previous.as_mut().unwrap()));
    let values = settle(sources);
    if let Some(history) = history {
        values
            .zip(history)
            .map(|((kind, visibility, thumb), inherited)| {
                (kind, bald_resolve_types::merge_visibility(visibility, inherited), thumb)
            })
            .collect()
    } else {
        values.collect()
    }
}

/// The symbol whose value an ld.lld expression passes on unchanged, and so
/// its type with it: lld's `ExprValue` carries the type through a bare
/// name, `ABSOLUTE(e)`, `ALIGN(e, n)` and the chosen arm of `c ? a : b`.
#[expect(clippy::wildcard_enum_match_arm)]
fn lld_value_symbol<'e>(
    expr: &'e Expr,
    condition: &dyn Fn(&Expr) -> Option<u64>,
    segment: &dyn Fn(&str) -> Option<u64>,
) -> Option<&'e [u8]> {
    match expr {
        Expr::Sym(name) => Some(name),
        Expr::Absolute(inner) | Expr::Align(Some(inner), _) => lld_value_symbol(inner, condition, segment),
        Expr::SegmentStart(name, default) if segment(name).is_none() => lld_value_symbol(default, condition, segment),
        Expr::Cond(c, a, b) => match condition(c)? {
            0 => lld_value_symbol(b, condition, segment),
            _ => lld_value_symbol(a, condition, segment),
        },
        _ => None,
    }
}

/// Every symbol an expression names, each time it names it.
#[expect(clippy::wildcard_enum_match_arm)]
fn symbols_named<'e>(expr: &'e Expr, out: &mut Vec<&'e [u8]>, condition: &dyn Fn(&Expr) -> Option<u64>) {
    match expr {
        Expr::Sym(name) => out.push(name),
        Expr::Cond(c, a, b) => {
            // The condition chooses a value, but its symbols do not supply
            // that value's ELF type (GNU ld's assign_src follows the arm).
            match condition(c) {
                Some(0) => symbols_named(b, out, condition),
                Some(_) => symbols_named(a, out, condition),
                None => {
                    symbols_named(a, out, condition);
                    symbols_named(b, out, condition);
                }
            }
        }
        Expr::CommandLine(_) => {}
        _ => {
            for child in expr.children() {
                symbols_named(child, out, condition);
            }
        }
    }
}

/// What ld.lld's expression value is relative to.
#[derive(Clone, Copy)]
enum Base {
    Relative(GlobalId),
    Absolute,
    /// Not modelled here (`ADDR`, `.`, a symbol the linker makes): the
    /// script evaluation's placement stands.
    Unknown,
}

#[expect(clippy::wildcard_enum_match_arm)]
fn lld_base(expr: &Expr, assigned: &[u8], resolution: &Resolution<'_>, files: &[FileRef<'_>]) -> Base {
    let base = |e: &Expr| lld_base(e, assigned, resolution, files);
    let combine = |op: BinOp, a: Base, b: Base| match (op, a, b) {
        (_, Base::Unknown, _) | (_, _, Base::Unknown) => Base::Unknown,
        // ld.lld's `add`, `bitAnd`, `bitOr` and `bitXor` keep the section
        // of their relative operand (`x = f & ~15` stays in `f`'s).
        (BinOp::Add | BinOp::And | BinOp::Or | BinOp::Xor, Base::Relative(g), _)
        | (BinOp::Add | BinOp::And | BinOp::Or | BinOp::Xor, _, Base::Relative(g)) => Base::Relative(g),
        (BinOp::Sub, a, Base::Absolute) => a,
        _ => Base::Absolute,
    };
    match expr {
        Expr::Num(_) => Base::Absolute,
        Expr::Sym(name) if name != assigned => {
            let Some(global) = resolution.lookup_idx(name) else {
                return Base::Unknown;
            };
            match resolution.globals[global.index()].def {
                Definition::Section(r) if files[r.file.index()].symbols[r.sym.index()].is_abs() => Base::Absolute,
                Definition::Section(_) => Base::Relative(global),
                Definition::Absolute { .. } => Base::Absolute,
                Definition::Common { .. }
                | Definition::LinkerDefined
                | Definition::WeakUndef
                | Definition::DeferredUndef
                | Definition::Dynamic { .. }
                | Definition::DiscardedCommon { .. } => Base::Unknown,
            }
        }
        Expr::Neg(a) | Expr::Not(a) => match base(a) {
            Base::Unknown => Base::Unknown,
            Base::Relative(_) | Base::Absolute => Base::Absolute,
        },
        Expr::Bin(op, a, b) => combine(*op, base(a), base(b)),
        // ld.lld's `ALIGN(e, n)` aligns `e`'s value within its section;
        // its `MAX` and `MIN` compare plain addresses.
        Expr::Align(Some(a), _) => base(a),
        Expr::Max(..) | Expr::Min(..) => Base::Absolute,
        Expr::Chain(first, rest) => {
            rest.iter().fold(base(first), |acc, (op, operand)| combine(*op, acc, base(operand)))
        }
        _ => Base::Unknown,
    }
}

/// Emit each settled value in assignment order. A later walk can reuse it
/// without inheriting the separate visibility history of its destination.
fn settle(mut sources: Vec<TypeSource>) -> impl ExactSizeIterator<Item = (u8, u8, bool)> {
    let mut path = Vec::new();
    (0..sources.len()).map(move |start| {
        let mut at = start;
        let mut value = loop {
            match sources[at] {
                TypeSource::Assignment(target, visibility) => {
                    // Revisiting this edge means a cycle. Leave its fallback
                    // in place until the path unwinds and merges visibility.
                    sources[at] = TypeSource::Value((STT_NOTYPE, 0, false));
                    path.push((at, visibility));
                    at = target;
                }
                TypeSource::Value(value) => break value,
            }
        };
        for (index, visibility) in path.drain(..).rev() {
            value.1 = bald_resolve_types::merge_visibility(value.1, visibility);
            sources[index] = TypeSource::Value(value);
        }
        value
    })
}

#[test]
fn cycles_use_default_type_but_retain_visibility() {
    use TypeSource::{Assignment, Value};
    let sources =
        vec![Assignment(0, 0), Assignment(2, 2), Assignment(1, 3), Assignment(4, 0), Value((STT_OBJECT, 2, true))];
    for (source, expected) in settle(sources).zip([
        (STT_NOTYPE, 0, false),
        (STT_NOTYPE, 2, false),
        (STT_NOTYPE, 3, false),
        (STT_OBJECT, 2, true),
        (STT_OBJECT, 2, true),
    ]) {
        assert_eq!(source, expected);
    }
}
