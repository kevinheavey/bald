//! The members the command line itself queues, in the order it queues them.
//!
//! An object's reference to a name a library read earlier provides queues
//! that member at once, in reference order. A library queues, as GNU ld walks
//! the first linker member's order, the member of every name still undefined
//! when it is read. Queued members load first in first out after the command
//! line; a definition later on the command line does not cancel a queued
//! member. (lld-link's own queue is `bald_pe_extract_queue`.)
use bald_pe_extract_types::{ArchiveSymbols, DefinitionSlots};
use std::sync::Arc;

/// What orders the names queued at the same input.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum Key {
    Reference(usize),
    Rank(u32),
}

pub struct Inputs<'s> {
    pub summaries: &'s [Arc<ArchiveSymbols>],
    pub slots: &'s [usize],
    /// Each object's place for its definitions: its slot, or 0 for an object
    /// the link generated (LTO output, directives) rather than read.
    pub definition_slots: &'s DefinitionSlots,
    pub definers: &'s [Option<(usize, u64)>],
    pub ranks: &'s [u32],
    pub symbol_count: usize,
}

/// Every name the eager objects reference, once, with whether a definition
/// later on the command line arrives after its member was queued. `keep_out`
/// names definitions that are not an object's (weak aliases, imports): they
/// keep their member out as before.
pub fn roots(inputs: Inputs<'_>, keep_out: impl Fn(usize) -> bool) -> Vec<(usize, bool)> {
    let Inputs { summaries, slots, definition_slots, definers, ranks, symbol_count: count } = inputs;
    const NONE: usize = usize::MAX;
    let mut first_definition = vec![NONE; count];
    for (symbols, &slot) in summaries.iter().zip(definition_slots.as_slice()) {
        for &id in &symbols.defined {
            if first_definition[id] == NONE {
                first_definition[id] = slot;
            }
        }
    }
    let mut seen = vec![false; count];
    let mut queued = Vec::new();
    let mut rest = Vec::new();
    for (symbols, &slot) in summaries.iter().zip(slots) {
        for (at, &id) in symbols.undefined.iter().enumerate() {
            if std::mem::replace(&mut seen[id], true) {
                continue;
            }
            let Some((archive, _)) = definers.get(id).copied().flatten() else {
                rest.push((id, false));
                continue;
            };
            if archive < slot {
                rest.push((id, false));
                continue;
            }
            let (time, key) = if archive > slot {
                (archive, Key::Rank(ranks.get(id).copied().unwrap_or(u32::MAX)))
            } else {
                (slot, Key::Reference(at))
            };
            let defined = first_definition[id];
            if defined != NONE && defined <= time {
                // Already defined when its member would have been queued.
                rest.push((id, false));
                continue;
            }
            queued.push((time, key, id, defined != NONE && !keep_out(id)));
        }
    }
    queued.sort_unstable_by(|a, b| (a.0, &a.1).cmp(&(b.0, &b.1)));
    queued.into_iter().map(|(_, _, id, pending)| (id, pending)).chain(rest).collect()
}
