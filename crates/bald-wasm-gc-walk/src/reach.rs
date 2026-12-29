//! The ordered walk: everything that the queued symbols lead to.
use anyhow::{Result, bail, ensure};
use bald_wasm_binary::Ref;
use bald_wasm_object::object::{Chunk, Object, Symbol};
use bald_wasm_values::reachable::Reachable;
use std::collections::BTreeSet;

/// What is live so far.
pub(crate) struct Marks {
    pub symbols: Reachable,
    pub code: Reachable,
    pub data: Reachable,
    pub globals: BTreeSet<Ref>,
    pub tags: BTreeSet<Ref>,
}

/// Archive members whose constructors and retained segments wait until one of their definitions is live.
pub(crate) struct Members {
    /// Those still waiting, by object. Empty if none ever was.
    pub waiting: Vec<bool>,
    /// Those with a live definition whose roots are not queued yet.
    pub reached: Vec<usize>,
    pub promoted: Vec<bool>,
}

/// Queue the symbols a live chunk references; type-index relocations are not edges.
pub(crate) fn push_relocs(queue: &mut Vec<Ref>, object: &Object<'_>, oi: usize, chunk: &Chunk<'_>) {
    for r in object.relocs(chunk) {
        if r.kind != 9
            && let Some(i) = r.symbol_index()
        {
            queue.push((oi, i.0 as usize));
        }
    }
}

pub(crate) fn local_no_strip(object: &Object<'_>, s: &Symbol<'_>) -> bool {
    s.kind != 3
        && s.local()
        && s.flags & 0x80 != 0
        // A local export_name roots its function through the export instead.
        && !(s.kind == 0 && object.export_name(s.index).is_some())
}

/// Queue what a live file keeps without a reference.
pub(crate) fn root_file(
    queue: &mut Vec<Ref>,
    live_data: &mut Reachable,
    object: &Object<'_>,
    oi: usize,
    kept: impl Fn(&str) -> Option<Ref>,
) {
    // A global constructor in a discarded COMDAT still runs: it is the kept
    // copy, as in wasm-ld. Only a local one goes with its group.
    for &(_, si) in &object.constructors {
        let symbol = &object.symbols[si];
        if !object.discarded(symbol) {
            queue.push((oi, si));
        } else if !symbol.local()
            && let Some(r) = kept(symbol.name)
        {
            queue.push(r);
        }
    }
    // Deliberately honor local NO_STRIP in a live file, unlike wasm-ld, which
    // roots only global symbols. It never makes the file live by itself.
    for (si, s) in object.symbols.iter().enumerate() {
        if local_no_strip(object, s) && !object.discarded(s) {
            queue.push((oi, si));
        }
    }
    for (di, d) in object.data.iter().enumerate() {
        if d.retain && !d.discarded && live_data.insert((oi, di)) {
            push_relocs(queue, object, oi, d);
        }
    }
}

/// Queue the symbols that a global's initializer names.
pub(crate) fn push_initializer(queue: &mut Vec<Ref>, object: &Object<'_>, oi: usize, gi: usize) -> Result<()> {
    for reference in &object.global_refs[gi] {
        if reference.kind != 6 {
            queue.push((oi, object.global_symbol(gi, reference)?));
        }
    }
    Ok(())
}

/// Mark what symbol `si` of `object` defines, and queue what that references.
fn expand(queue: &mut Vec<Ref>, marks: &mut Marks, object: &Object<'_>, oi: usize, si: usize) -> Result<()> {
    let s = &object.symbols[si];
    ensure!(!object.discarded(s), "reference to discarded COMDAT local symbol {}", s.name);
    if s.common() || s.absolute() {
        return Ok(());
    }
    match s.kind {
        0 => {
            let ci = s.index as usize - object.imports.len();
            if marks.code.insert((oi, ci)) {
                push_relocs(queue, object, oi, &object.code[ci]);
            }
        }
        1 => {
            let di = s.index as usize;
            if marks.data.insert((oi, di)) {
                push_relocs(queue, object, oi, &object.data[di]);
            }
        }
        2 => {
            let gi = s.index as usize - object.globals.len();
            if marks.globals.insert((oi, gi)) {
                push_initializer(queue, object, oi, gi)?;
                push_relocs(queue, object, oi, &object.defined_globals[gi]);
            }
        }
        4 => {
            marks.tags.insert((oi, s.index as usize - object.tag_imports.len()));
        }
        5 => {}
        _ => bail!("unsupported live symbol {}", s.name),
    }
    Ok(())
}

/// Empty the queue.
fn drain(
    queue: &mut Vec<Ref>,
    marks: &mut Marks,
    members: &mut Members,
    objects: &[Object<'_>],
    resolve: impl Fn(Ref) -> Ref,
) -> Result<()> {
    while let Some(r) = queue.pop() {
        let r = resolve(r);
        if !marks.symbols.insert(r) {
            continue;
        }
        let object = &objects[r.0];
        if object.symbols[r.1].undefined() {
            continue;
        }
        if let Some(true) = members.waiting.get(r.0).copied() {
            members.waiting[r.0] = false;
            members.reached.push(r.0);
        }
        expand(queue, marks, object, r.0, r.1)?;
    }
    Ok(())
}

/// Whether a symbol that `object` defines is live.
fn touched(marks: &Marks, object: &Object<'_>, oi: usize) -> bool {
    for (si, s) in object.symbols.iter().enumerate() {
        if !s.undefined() && marks.symbols.contains(&(oi, si)) {
            return true;
        }
    }
    false
}

/// Sort the `pending` archive members into those with a live definition and the others.
pub(crate) fn members(marks: &Marks, objects: &[Object<'_>], pending: &[usize]) -> Members {
    let mut waiting = vec![false; if pending.is_empty() { 0 } else { objects.len() }];
    let mut reached = Vec::new();
    for &oi in pending {
        if touched(marks, &objects[oi], oi) {
            reached.push(oi);
        } else {
            waiting[oi] = true;
        }
    }
    Members { waiting, reached, promoted: vec![false; objects.len()] }
}

/// Mark everything that the queue leads to, with the roots of each archive member that this makes live.
pub(crate) fn reach(
    queue: &mut Vec<Ref>,
    marks: &mut Marks,
    members: &mut Members,
    objects: &[Object<'_>],
    resolve: impl Fn(Ref) -> Ref,
    kept: impl Fn(&str) -> Option<Ref>,
) -> Result<()> {
    loop {
        drain(queue, marks, members, objects, &resolve)?;
        if members.reached.is_empty() {
            return Ok(());
        }
        // A deferred archive member with a live definition roots the rest.
        members.reached.sort_unstable();
        for oi in std::mem::take(&mut members.reached) {
            members.promoted[oi] = true;
            root_file(queue, &mut marks.data, &objects[oi], oi, &kept);
        }
    }
}
