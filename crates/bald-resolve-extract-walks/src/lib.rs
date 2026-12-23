//! Each lazy member's work for LLD-order extraction, split by kind ahead of
//! the drain. The drain walks an extracted member's symbols on one thread:
//! on Chrome release 2.78M symbols of 23.8k members, definitions and
//! references interleaved so that about every other symbol mispredicted.
//! Built on every core before the drain, the definitions to raise and the
//! references to check sit in two flat lists, and names without an entry
//! are already gone.
//!
//! Raising a member's definitions before checking its references only
//! drops references to names the member itself defines: queued, each of
//! those would be settled when popped (`QueueEntry::settled`), as lld
//! resolves a member's own definitions before fetching for its undefined
//! names.
pub mod lists;
use anyhow::Result;
use bald_input_types::{GsymMeta, LazySym};
use bald_resolve_extract_chosen::{Chosen, MemberSymbols};
use bald_resolve_extract_queue::{Cause, QueueEntry};
use bald_resolve_lazy_table::{Definition, EntryRef, LazyTable};
use rayon::prelude::*;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

/// A reference to check, in symbol order: an undefined name, or a common
/// one that a strong definition may upgrade.
#[derive(Clone, Copy)]
struct Reference<'table> {
    entry: EntryRef<'table>,
    common: bool,
    local: bool,
}

const CHUNK: usize = 256;

struct Chunk<'table> {
    definitions: Vec<(EntryRef<'table>, Definition)>,
    references: Vec<Reference<'table>>,
    /// Each member's first definition and reference, then the chunk's ends.
    starts: Vec<(u32, u32)>,
    /// Undefined references to names a shared library also references
    /// (see [`Walks::bound_references`]), with each member's first.
    bound: Vec<(EntryRef<'table>, bool)>,
    bound_starts: Vec<u32>,
    /// Members left to the plain walk (a definition missing from the table).
    plain: Vec<bool>,
}

/// The members' walks, a chunk at a time: the drain starts before they are
/// all built, and a member whose chunk is not built yet takes the plain walk.
pub struct Walks<'table> {
    chunks: Vec<bald_par::Once<Chunk<'table>>>,
}

type Member<'w, 'table> = (&'w [(EntryRef<'table>, Definition)], &'w [Reference<'table>]);

impl<'table> Walks<'table> {
    /// Room for `count` members' walks, none built yet.
    pub fn new(count: usize) -> Self {
        Self { chunks: (0..count.div_ceil(CHUNK)).map(|_| bald_par::Once::new()).collect() }
    }

    /// Split `count` members' symbols, as `members` gives them, on every
    /// worker that takes part, a chunk at a time in member order, until
    /// `stop` is set.
    pub fn fill<'a, 'link, M>(
        &self,
        par: &bald_par::Par,
        lazy: &'table LazyTable,
        count: usize,
        members: &M,
        bound: Option<&(dyn Fn(EntryRef<'table>) -> bool + Sync)>,
        stop: &AtomicBool,
    ) where
        'link: 'a,
        'table: 'a,
        M: Fn(usize) -> Option<MemberSymbols<'a, 'link, 'table>> + Sync,
    {
        let next = AtomicUsize::new(0);
        par.into_iter(0..rayon::current_num_threads()).with_max_len(1).for_each(|_| {
            while !stop.load(Ordering::Relaxed) {
                let chunk = next.fetch_add(1, Ordering::Relaxed);
                let Some(cell) = self.chunks.get(chunk) else { break };
                let members_here = chunk * CHUNK..((chunk + 1) * CHUNK).min(count);
                let _ = cell.set(Chunk::build(lazy, members_here, members, bound));
            }
        });
    }

    fn member(&self, member: usize) -> Option<Member<'_, 'table>> {
        let chunk = self.chunks.get(member / CHUNK)?.get()?;
        let at = member % CHUNK;
        if *chunk.plain.get(at)? {
            return None;
        }
        let ((definitions, references), (definitions_end, references_end)) = (chunk.starts[at], chunk.starts[at + 1]);
        Some((
            &chunk.definitions[definitions as usize..definitions_end as usize],
            &chunk.references[references as usize..references_end as usize],
        ))
    }
}

impl<'table> Walks<'table> {
    /// A member's undefined references, in symbol order, to the names the
    /// build's `bound` test took (weak or not): the ordered drain tracks
    /// those names' bindings, and the test spares it walking every symbol
    /// of every member for them.
    /// `None` while the member's chunk is not built: see [`bound_references_of`].
    pub fn bound_references(&self, member: usize) -> Option<&[(EntryRef<'table>, bool)]> {
        let chunk = self.chunks.get(member / CHUNK)?.get()?;
        let at = member % CHUNK;
        Some(&chunk.bound[chunk.bound_starts[at] as usize..chunk.bound_starts[at + 1] as usize])
    }
}

/// A member's undefined references to the names `bound` takes, in symbol
/// order (weak or not): what [`Walks::bound_references`] lists once built.
pub fn bound_references_of<'table>(
    (symbols, _, resolved): MemberSymbols<'_, '_, 'table>,
    bound: &dyn Fn(EntryRef<'table>) -> bool,
    mut visit: impl FnMut(EntryRef<'table>, bool),
) {
    for (symbol, entry) in symbols.iter().zip(resolved) {
        let weak = matches!(symbol, LazySym::WeakUndef(_));
        if let Some(entry) = entry.filter(|&entry| (weak || matches!(symbol, LazySym::StrongUndef(_))) && bound(entry))
        {
            visit(entry, weak);
        }
    }
}

impl<'table> Chunk<'table> {
    /// Split the symbols of `members_here`.
    fn build<'a, 'link, M>(
        lazy: &'table LazyTable,
        members_here: std::ops::Range<usize>,
        members: &M,
        bound: Option<&(dyn Fn(EntryRef<'table>) -> bool + Sync)>,
    ) -> Self
    where
        'link: 'a,
        'table: 'a,
        M: Fn(usize) -> Option<MemberSymbols<'a, 'link, 'table>> + Sync,
    {
        let mut out = Chunk {
            definitions: Vec::new(),
            references: Vec::new(),
            starts: Vec::with_capacity(members_here.len() + 1),
            plain: Vec::with_capacity(members_here.len()),
            bound: Vec::new(),
            bound_starts: Vec::with_capacity(members_here.len() + 1),
        };
        for member in members_here {
            let start = (out.definitions.len(), out.references.len());
            out.starts.push((start.0 as u32, start.1 as u32));
            out.bound_starts.push(out.bound.len() as u32);
            let symbols = members(member);
            if let (Some(bound), Some(symbols)) = (bound, symbols) {
                bound_references_of(symbols, bound, |entry, weak| out.bound.push((entry, weak)));
            }
            let split = symbols.is_some_and(|symbols| split(lazy, symbols, &mut out));
            if !split {
                out.definitions.truncate(start.0);
                out.references.truncate(start.1);
            }
            out.plain.push(!split);
        }
        out.starts.push((out.definitions.len() as u32, out.references.len() as u32));
        out.bound_starts.push(out.bound.len() as u32);
        out
    }
}

/// Append one member's split symbols to `out`; false if one of its
/// definitions has no entry, which the plain walk reports.
fn split<'table>(
    lazy: &LazyTable,
    (symbols, metadata, resolved): MemberSymbols<'_, '_, 'table>,
    out: &mut Chunk<'table>,
) -> bool {
    for (index, (symbol, &entry)) in symbols.iter().zip(resolved).enumerate() {
        let state = match symbol {
            LazySym::Common(_) => Definition::Common,
            LazySym::Def(_) => Definition::Weak,
            LazySym::StrongDef(_) => Definition::Real,
            LazySym::StrongUndef(_) => {
                if let Some(entry) = entry {
                    let local = metadata.get(index).is_some_and(|meta| meta.flags & GsymMeta::LOCAL_REFERENCE != 0);
                    out.references.push(Reference { entry, common: false, local });
                }
                continue;
            }
            LazySym::WeakUndef(_) => continue,
        };
        match entry {
            Some(entry) => out.definitions.push((entry, state)),
            None if metadata.get(index).is_some_and(|meta| lazy.definition_is_unused(meta)) => continue,
            None => return false,
        }
        if let (LazySym::Common(_), Some(entry)) = (symbol, entry) {
            out.references.push(Reference { entry, common: true, local: false });
        }
    }
    true
}

/// `append_references` for an extracted member: from its split symbols
/// when the drain is in LLD order and names no causes, else symbol by symbol.
#[expect(clippy::too_many_arguments, reason = "append_references' arguments, and the split symbols")]
pub fn append<'link, 'table, const LLD: bool, R>(
    walks: Option<&Walks<'table>>,
    listed: Option<&[u32]>,
    lazy: &LazyTable,
    chosen: &Chosen,
    symbols: MemberSymbols<'_, 'link, 'table>,
    (rename, want_why): (&R, bool),
    member: usize,
    live: &[bool],
    (entries, causes): (&mut Vec<QueueEntry<'table>>, &mut Vec<Cause<'link>>),
) -> Result<()>
where
    R: Fn(&[u8]) -> Option<&'link [u8]>,
{
    let split = walks.filter(|_| LLD && !want_why).and_then(|walks| walks.member(member));
    let Some((definitions, references)) = split else {
        use bald_resolve_extract_symbols::append_rows;
        let resolved = symbols.2;
        return match listed.filter(|_| !LLD) {
            Some(listed) => {
                let rows = listed.iter().enumerate().map(|(at, &row)| {
                    if let Some(&ahead) = listed.get(at + 8)
                        && let Some(entry) = resolved[ahead as usize]
                    {
                        entry.prefetch(lazy);
                    }
                    row as usize
                });
                append_rows::<LLD, _>(lazy, chosen, symbols, rows, rename, want_why, member, live, entries, causes)
            }
            None => bald_resolve_extract_symbols::append_references::<LLD, _>(
                lazy, chosen, symbols, rename, want_why, member, live, entries, causes,
            ),
        };
    };
    for &(entry, state) in definitions {
        entry.raise_definition(lazy, state);
    }
    for reference in references {
        let entry = reference.entry;
        if reference.common {
            if entry.dup() {
                chosen.contest();
            }
            let upgrade = lazy.pick_strong(entry, member);
            let order = lazy.order();
            entries.push(QueueEntry {
                member: upgrade.filter(|upgrade| {
                    !order.common_backward(upgrade.index(), member)
                        && !chosen.upgrade_blocked(order, entry, member, upgrade.index())
                }),
                ..QueueEntry::new::<true>(lazy, entry)
            });
            continue;
        }
        // A shared library's definition does not satisfy a hidden reference.
        let unmet = entry.definition_state(lazy) == Definition::None
            || (reference.local && entry.regular_state(lazy) == Definition::None);
        if !unmet {
            continue;
        }
        let provider = lazy.pick(entry, member);
        if live[provider.index()] {
            continue;
        }
        entries.push(QueueEntry {
            blocked: lazy.order().blocks(provider.index(), member),
            local: reference.local,
            ..QueueEntry::picked(entry, provider)
        });
    }
    Ok(())
}
