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
use anyhow::Result;
use bald_input_types::{GsymMeta, LazySym};
use bald_resolve_extract_chosen::{Chosen, MemberSymbols};
use bald_resolve_extract_queue::{Cause, QueueEntry};
use bald_resolve_lazy_table::{Definition, EntryRef, LazyTable};
use rayon::prelude::*;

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
    /// Members left to the plain walk (a definition missing from the table).
    plain: Vec<bool>,
}

pub struct Walks<'table> {
    chunks: Vec<Chunk<'table>>,
}

type Member<'w, 'table> = (&'w [(EntryRef<'table>, Definition)], &'w [Reference<'table>]);

impl<'table> Walks<'table> {
    /// Split `count` members' symbols, as `members` gives them, on every core.
    pub fn build<'a, 'link, M>(lazy: &'table LazyTable, count: usize, members: &M) -> Self
    where
        'link: 'a,
        'table: 'a,
        M: Fn(usize) -> Option<MemberSymbols<'a, 'link, 'table>> + Sync,
    {
        let chunks = (0..count.div_ceil(CHUNK))
            .into_par_iter()
            .map(|chunk| {
                let members_here = chunk * CHUNK..((chunk + 1) * CHUNK).min(count);
                let mut out = Chunk {
                    definitions: Vec::new(),
                    references: Vec::new(),
                    starts: Vec::with_capacity(members_here.len() + 1),
                    plain: Vec::with_capacity(members_here.len()),
                };
                for member in members_here {
                    let start = (out.definitions.len(), out.references.len());
                    out.starts.push((start.0 as u32, start.1 as u32));
                    let split = members(member).is_some_and(|symbols| split(lazy, symbols, &mut out));
                    if !split {
                        out.definitions.truncate(start.0);
                        out.references.truncate(start.1);
                    }
                    out.plain.push(!split);
                }
                out.starts.push((out.definitions.len() as u32, out.references.len() as u32));
                out
            })
            .collect();
        Self { chunks }
    }

    fn member(&self, member: usize) -> Option<Member<'_, 'table>> {
        let chunk = self.chunks.get(member / CHUNK)?;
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
        return bald_resolve_extract_members::symbols::append_references::<LLD, _>(
            lazy, chosen, symbols, rename, want_why, member, live, entries, causes,
        );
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
