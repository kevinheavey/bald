//! Which of several definitions a name goes to.
use crate::definitions::Definitions;
use crate::link::same_function_type;
use crate::object::{Object, Symbol};
use bald_wasm_binary::Ref;
use hashbrown::HashSet;

/// What decides between two definitions besides their strength.
#[derive(Clone, Copy)]
pub struct Rules<'x> {
    /// A second strong definition is no error.
    pub multiple: bool,
    /// Names whose definition in bitcode prevailed.
    pub bitcode: &'x HashSet<String>,
    /// The objects that LTO generated.
    pub generated: &'x [usize],
}

/// Definition strength: weak < common < strong.
pub fn rank(s: &Symbol) -> u8 {
    if s.weak() {
        0
    } else if s.common() {
        1
    } else {
        2
    }
}

/// The definition that keeps the name. Ordinary selection has no diagnostic
/// side effects: none means that the ordered variant and diagnostic pass has
/// to decide.
pub fn ordinary_winner(objects: &[Object<'_>], rules: Rules<'_>, old: Ref, new: Ref) -> Option<Ref> {
    let prev = &objects[old.0].symbols[old.1];
    let symbol = &objects[new.0].symbols[new.1];
    if prev.kind != symbol.kind || (symbol.kind == 0 && !same_function_type(objects, old, new).unwrap_or(false)) {
        return None;
    }
    if rules.bitcode.contains(symbol.name) {
        let new_lto = rules.generated.contains(&new.0);
        let old_lto = rules.generated.contains(&old.0);
        if new_lto != old_lto {
            return Some(if new_lto { new } else { old });
        }
    }
    let (before, after) = (rank(prev), rank(symbol));
    // Two strong definitions.
    if before == 2 && after == 2 && !rules.multiple {
        return None;
    }
    Some(if after > before { new } else { old })
}

/// Archive closure supplies the same definitions in input order as the final
/// selection pass. Reuse its name IDs, but defer all exceptional diagnostics to
/// the full pass so signature conflicts keep their diagnostic precedence.
pub fn record_definition<'a>(
    slots: &mut Vec<Option<(&'a str, Ref)>>,
    id: usize,
    objects: &[Object<'a>],
    rules: Rules<'_>,
    new: Ref,
) -> Option<()> {
    if objects[new.0].discarded(&objects[new.0].symbols[new.1]) {
        return Some(());
    }
    if slots.len() <= id {
        slots.resize(id + 1, None);
    }
    match &mut slots[id] {
        Some((_, old)) => {
            *old = ordinary_winner(objects, rules, *old, new)?;
        }
        slot @ None => *slot = Some((objects[new.0].symbols[new.1].name, new)),
    }
    Some(())
}

/// Put the definitions of the active objects in the table, which is empty.
/// None as for `ordinary_winner`.
pub fn ordinary_definitions<'a>(
    objects: &[Object<'a>],
    active: &[bool],
    rules: Rules<'_>,
    defs: &mut Definitions<'a>,
) -> Option<()> {
    for (index, object) in objects.iter().enumerate() {
        if active[index] {
            object_definitions(objects, rules, defs, index, object)?;
        }
    }
    Some(())
}

fn object_definitions<'a>(
    objects: &[Object<'a>],
    rules: Rules<'_>,
    defs: &mut Definitions<'a>,
    index: usize,
    object: &Object<'a>,
) -> Option<()> {
    for (at, symbol) in object.symbols.iter().enumerate() {
        if offers(object, symbol) {
            meet_definition(objects, rules, defs, symbol.name, (index, at))?;
        }
    }
    Some(())
}

/// Whether the symbol defines its name for other objects.
#[inline]
pub fn offers(object: &Object<'_>, symbol: &Symbol<'_>) -> bool {
    !symbol.undefined() && !symbol.local() && symbol.kind != 3 && !object.discarded(symbol)
}

#[inline]
fn meet_definition<'a>(
    objects: &[Object<'a>],
    rules: Rules<'_>,
    defs: &mut Definitions<'a>,
    name: &'a str,
    new: Ref,
) -> Option<()> {
    if let Some(old) = defs.meet(name, new) {
        *old = ordinary_winner(objects, rules, *old, new)?;
    }
    Some(())
}

/// As in wasm-ld, a definition met first keeps its name against an equally
/// strong one listed before it: one in a member that its own object, still
/// being parsed, extracted (see load_order::Order::first_definitions).
pub fn keep_first_definitions<'a>(objects: &[Object<'a>], rules: Rules<'_>, defs: &mut Definitions<'a>, first: &[Ref]) {
    for &r in first {
        let symbol = &objects[r.0].symbols[r.1];
        let Some(&current) = defs.get(symbol.name) else {
            continue;
        };
        let other = &objects[current.0].symbols[current.1];
        if current != r
            && other.kind == symbol.kind
            && rank(symbol) >= rank(other)
            && !objects[r.0].discarded(symbol)
            && !rules.bitcode.contains(symbol.name)
            && (symbol.kind != 0 || same_function_type(objects, r, current).unwrap_or(false))
        {
            defs.insert(symbol.name, r);
        }
    }
}
