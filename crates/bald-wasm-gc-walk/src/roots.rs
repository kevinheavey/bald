//! What is live without a reference from live code: the symbols that flags and options ask for, and what files keep.
use crate::reach::{Marks, local_no_strip, push_initializer, push_relocs, root_file};
use anyhow::Result;
use bald_wasm_binary::Ref;
use bald_wasm_object::object::{Object, Symbol};
use bald_wasm_values::reachable::Reachable;
use std::collections::BTreeSet;

/// The options that decide which symbols are roots.
#[derive(Clone, Copy)]
pub(crate) struct Policy {
    pub gc: bool,
    pub export_all: bool,
    pub export_dynamic: bool,
}

/// What roots need to know about names.
pub(crate) trait Names {
    /// The definition that stands for a symbol.
    fn resolve(&self, at: Ref) -> Ref;
    /// The symbol that names the original body of a wrapper's definition.
    fn original(&self, at: Ref) -> Option<Ref>;
    /// Whether the linker defines this symbol and does not export it.
    fn internal(&self, at: Ref, s: &Symbol<'_>) -> bool;
    /// Whether another signature of this name was seen first.
    fn suppressed(&self, s: &Symbol<'_>) -> bool;
    /// Whether an undefined symbol stays without `--gc-sections`.
    fn stays(&self, object: &Object<'_>, s: &Symbol<'_>) -> bool;
    /// Whether `s` is a definition whose name now belongs to a wrapper that no input has.
    fn unwrapped(&self, s: &Symbol<'_>, r: Ref) -> bool;
}

/// Whether flags or options export the definition `s`.
fn exports(names: &impl Names, policy: Policy, objects: &[Object<'_>], at: Ref, s: &Symbol<'_>) -> bool {
    if s.undefined() || s.local() || names.internal(at, s) || names.suppressed(s) {
        return false;
    }
    if policy.export_all || (s.flags & 0x20 != 0 && (names.original(at).is_some() || names.resolve(at) == at)) {
        return true;
    }
    if !policy.export_dynamic {
        return false;
    }
    // Export the chosen definition's visibility, rather
    // than a discarded weak copy's input visibility.
    let r = definition(names, at);
    objects[r.0].symbols[r.1].flags & 4 == 0
}

fn definition(names: &impl Names, at: Ref) -> Ref {
    match names.original(at) {
        Some(r) => r,
        None => names.resolve(at),
    }
}

/// The definition that a symbol keeps for its flags or the options, and whether it is exported.
fn root(
    names: &impl Names,
    policy: Policy,
    objects: &[Object<'_>],
    o: &Object<'_>,
    s: &Symbol<'_>,
    at: Ref,
) -> Option<(Ref, bool)> {
    if s.kind == 3 || o.discarded(s) {
        return None;
    }
    let export = exports(names, policy, objects, at, s);
    // Local NO_STRIP roots with its file (see `root_file`), so it
    // cannot promote a deferred archive member.
    // Nor does a losing variant's NO_STRIP keep its body (wasm-ld
    // roots only the symbol that holds the name).
    let keep = (s.flags & 0x80 != 0 && !s.local() && names.resolve(at) == at && !names.suppressed(s))
        || (!policy.gc && (!s.undefined() || s.kind == 5 || names.stays(o, s)));
    if !export && !keep {
        return None;
    }
    let r = definition(names, at);
    // A --wrap'ed definition now names a wrapper that may be missing.
    // As in wasm-ld, which exports only definitions, that does not
    // export or pull in the undefined wrapper.
    let export = export && !objects[r.0].symbols[r.1].undefined();
    if (!export && !keep) || (!s.undefined() && names.unwrapped(s, r)) {
        return None;
    }
    Some((r, export))
}

/// Queue the symbols that flags and options keep. Returns those to export, in order, each with its definition.
pub(crate) fn symbols(
    queue: &mut Vec<Ref>,
    names: &impl Names,
    policy: Policy,
    objects: &[Object<'_>],
    active: &[bool],
) -> Vec<(Ref, Ref)> {
    let mut exported = Vec::new();
    for (oi, &on) in active.iter().enumerate() {
        if !on {
            continue;
        }
        let o = &objects[oi];
        for (si, s) in o.symbols.iter().enumerate() {
            if let Some((r, export)) = root(names, policy, objects, o, s, (oi, si)) {
                queue.push(r);
                if export {
                    exported.push(((oi, si), r));
                }
            }
        }
    }
    exported
}

/// Whether a file keeps anything without a reference.
fn rooted(object: &Object<'_>) -> bool {
    if !object.constructors.is_empty() {
        return true;
    }
    for d in &object.data {
        if d.retain {
            return true;
        }
    }
    for s in &object.symbols {
        if local_no_strip(object, s) {
            return true;
        }
    }
    false
}

fn whole_code(queue: &mut Vec<Ref>, live: &mut Reachable, o: &Object<'_>, oi: usize) {
    for (ci, c) in o.code.iter().enumerate() {
        if !c.discarded {
            live.insert((oi, ci));
            push_relocs(queue, o, oi, c);
        }
    }
}

fn whole_data(queue: &mut Vec<Ref>, live: &mut Reachable, o: &Object<'_>, oi: usize) {
    for (di, d) in o.data.iter().enumerate() {
        if !d.discarded {
            live.insert((oi, di));
            push_relocs(queue, o, oi, d);
        }
    }
}

fn whole_tags(live: &mut BTreeSet<Ref>, o: &Object<'_>, oi: usize) {
    for (ti, &discarded) in o.discarded_tags.iter().enumerate() {
        if !discarded {
            live.insert((oi, ti));
        }
    }
}

fn whole_globals(queue: &mut Vec<Ref>, live: &mut BTreeSet<Ref>, o: &Object<'_>, oi: usize) -> Result<()> {
    for (gi, global) in o.defined_globals.iter().enumerate() {
        if !global.discarded {
            live.insert((oi, gi));
            push_initializer(queue, o, oi, gi)?;
            push_relocs(queue, o, oi, global);
        }
    }
    Ok(())
}

fn whole_customs(queue: &mut Vec<Ref>, o: &Object<'_>, oi: usize, describes: impl Fn(&str) -> bool) {
    for custom in &o.custom {
        if !custom.chunk.discarded && !describes(&custom.name) {
            push_relocs(queue, o, oi, &custom.chunk);
        }
    }
}

/// Mark a whole file, as without `--gc-sections`.
fn whole(
    queue: &mut Vec<Ref>,
    marks: &mut Marks,
    o: &Object<'_>,
    oi: usize,
    describes: impl Fn(&str) -> bool,
) -> Result<()> {
    whole_code(queue, &mut marks.code, o, oi);
    whole_tags(&mut marks.tags, o, oi);
    whole_globals(queue, &mut marks.globals, o, oi)?;
    whole_customs(queue, o, oi, describes);
    whole_data(queue, &mut marks.data, o, oi);
    Ok(())
}

/// Queue and mark what files keep without a reference. An archive member's constructors and retained segments
/// wait until one of its definitions is live, as in wasm-ld. Returns those members.
///
/// `describes` says which custom sections keep nothing.
pub(crate) fn files(
    queue: &mut Vec<Ref>,
    marks: &mut Marks,
    gc: bool,
    objects: &[Object<'_>],
    active: &[bool],
    kept: impl Fn(&str) -> Option<Ref>,
    describes: impl Fn(&str) -> bool,
) -> Result<Vec<usize>> {
    let mut pending = Vec::new();
    for (oi, &on) in active.iter().enumerate() {
        if !on {
            continue;
        }
        let o = &objects[oi];
        if gc && o.lazy {
            if rooted(o) {
                pending.push(oi);
            }
            continue;
        }
        root_file(queue, &mut marks.data, o, oi, &kept);
        if !gc {
            whole(queue, marks, o, oi, &describes)?;
        }
    }
    Ok(pending)
}
