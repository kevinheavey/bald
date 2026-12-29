//! One worker of the parallel walk.
use crate::object::{Chunk, Object, Symbol};
use bald_wasm_binary::Ref;

/// What all workers share. Each marking method marks one thing, and says whether this call was the first to do so.
pub(crate) trait Shared {
    fn resolve(&self, r: Ref) -> Ref;
    fn symbol(&mut self, r: Ref) -> bool;
    fn code(&mut self, r: Ref) -> bool;
    fn data(&mut self, r: Ref) -> bool;
    fn global(&mut self, r: Ref) -> bool;
    fn tag(&mut self, r: Ref) -> bool;
    /// Whether some worker failed.
    fn failed(&self) -> bool;
    /// Count one more job, unless there are enough.
    fn split(&mut self) -> bool;
    /// Start a counted job, whose worker expands `batch`.
    fn spawn(&mut self, batch: Vec<Ref>);
}

/// Whether `s` is data without outgoing edges.
fn literal(o: &Object<'_>, s: &Symbol<'_>) -> bool {
    s.kind == 1
        && !s.undefined()
        && !s.common()
        && !s.absolute()
        && !o.discarded(s)
        && o.data[s.index as usize].relocs.is_empty()
}

/// Mark the symbol that stands for `r`. If this call was the first, the symbol is now for this worker to expand.
#[inline]
fn enqueue(shared: &mut impl Shared, objects: &[Object<'_>], r: Ref, found: &mut Vec<Ref>) {
    let r = shared.resolve(r);
    if shared.symbol(r) {
        let object = &objects[r.0];
        let symbol = &object.symbols[r.1];
        // Literal data has no outgoing edges. Mark it on the discovering
        // worker instead of creating a frontier item (and potentially a
        // separate task) solely to mark the segment in the next round.
        if literal(object, symbol) {
            shared.data((r.0, symbol.index as usize));
        } else {
            found.push(r);
        }
    }
}

/// Mark the symbols that a chunk references.
#[inline]
fn enqueue_relocs(
    shared: &mut impl Shared,
    objects: &[Object<'_>],
    o: &Object<'_>,
    oi: usize,
    chunk: &Chunk<'_>,
    found: &mut Vec<Ref>,
) {
    for reloc in o.relocs(chunk) {
        if reloc.kind != 9
            && let Some(symbol) = reloc.symbol_index()
        {
            enqueue(shared, objects, (oi, symbol.0 as usize), found);
        }
    }
}

/// Mark the symbols that a global's initializer names. Returns false if one has none.
fn enqueue_initializer(
    shared: &mut impl Shared,
    objects: &[Object<'_>],
    o: &Object<'_>,
    oi: usize,
    gi: usize,
    found: &mut Vec<Ref>,
) -> bool {
    for reference in &o.global_refs[gi] {
        if reference.kind != 6 {
            let Ok(symbol) = o.global_symbol(gi, reference) else {
                return false;
            };
            enqueue(shared, objects, (oi, symbol), found);
        }
    }
    true
}

/// Mark what a live symbol defines, and what that references. Returns false for a symbol that only the ordered walk
/// reports.
fn expand(shared: &mut impl Shared, objects: &[Object<'_>], r: Ref, found: &mut Vec<Ref>) -> bool {
    let o = &objects[r.0];
    let s = &o.symbols[r.1];
    if s.undefined() {
        return true;
    }
    if o.discarded(s) {
        return false;
    }
    if s.common() || s.absolute() {
        return true;
    }
    let chunk = match s.kind {
        0 => {
            let index = s.index as usize - o.imports.len();
            if !shared.code((r.0, index)) {
                return true;
            }
            &o.code[index]
        }
        1 => {
            let index = s.index as usize;
            if !shared.data((r.0, index)) {
                return true;
            }
            &o.data[index]
        }
        2 => {
            let index = s.index as usize - o.globals.len();
            if !shared.global((r.0, index)) {
                return true;
            }
            if !enqueue_initializer(shared, objects, o, r.0, index, found) {
                return false;
            }
            &o.defined_globals[index]
        }
        4 => {
            shared.tag((r.0, s.index as usize - o.tag_imports.len()));
            return true;
        }
        5 => return true,
        _ => return false,
    };
    enqueue_relocs(shared, objects, o, r.0, chunk, found);
    true
}

/// Expand a batch. Returns false if this or another worker met a symbol that only the ordered walk reports.
fn expand_batch(shared: &mut impl Shared, objects: &[Object<'_>], batch: &[Ref], found: &mut Vec<Ref>) -> bool {
    if shared.failed() {
        return false;
    }
    for &r in batch {
        if !expand(shared, objects, r, found) {
            return false;
        }
    }
    true
}

/// Expand a batch and all that it leads to, except what goes to other workers. Returns false after a failure.
#[inline]
pub(crate) fn work(shared: &mut impl Shared, objects: &[Object<'_>], mut batch: Vec<Ref>) -> bool {
    let mut found = Vec::new();
    loop {
        if !expand_batch(shared, objects, &batch, &mut found) {
            return false;
        }
        if found.is_empty() {
            return true;
        }
        while found.len() > 1 && shared.split() {
            shared.spawn(found.split_off(found.len() / 2));
        }
        std::mem::swap(&mut found, &mut batch);
        found.clear();
    }
}

/// Mark the queue. Returns the symbols that the first jobs expand.
pub(crate) fn seed(shared: &mut impl Shared, objects: &[Object<'_>], queue: &[Ref]) -> Vec<Ref> {
    let mut found = Vec::new();
    for &r in queue {
        enqueue(shared, objects, r, &mut found);
    }
    found
}
