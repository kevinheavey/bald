//! Each lazy member's definitions and strong references, for the walks in GNU ld's scan order.
//! Selection may repeat that walk several times, and a member's definitions
//! are the same in each. Which strong references count depends on the shared
//! libraries that are active, so those are listed whole, by row. Most definitions of a large C++ link are of names that
//! nothing asks for, and are already gone from these lists.
use bald_input_types::{GsymMeta, LazyKind, LazyRows};
use bald_resolve_lazy_table::{Definition, EntryRef, LazyTable};
use rayon::prelude::*;
use std::ops::Range;

const CHUNK: usize = 64;

pub struct MemberLists<'table> {
    chunks: Vec<Chunk<'table>>,
}

struct Chunk<'table> {
    rows: Vec<(EntryRef<'table>, Definition)>,
    /// Strong references' and commons' places among their member's symbols.
    references: Vec<u32>,
    /// Where each member's rows end; `None` for a member left to the walk
    /// over its symbols, which reports a definition missing from the table.
    members: Vec<Option<(Range<usize>, Range<usize>)>>,
}

type Member<'s, 'table> = (&'s [(EntryRef<'table>, Definition)], &'s [u32]);

impl<'table> MemberLists<'table> {
    pub fn new<'a, 'link, M>(par: &bald_par::Par, lazy: &'table LazyTable, count: usize, members: &M) -> Self
    where
        'link: 'a,
        'table: 'a,
        M: Fn(usize) -> Option<Symbols<'a, 'link, 'table>> + Sync,
    {
        let chunks = (par.into_iter(0..count.div_ceil(CHUNK)))
            .map(|chunk| {
                let mut out = Chunk { rows: Vec::new(), references: Vec::new(), members: Vec::with_capacity(CHUNK) };
                for member in chunk * CHUNK..((chunk + 1) * CHUNK).min(count) {
                    let (start, first) = (out.rows.len(), out.references.len());
                    let listed = members(member).is_some_and(|symbols| list(lazy, symbols, &mut out));
                    if !listed {
                        out.rows.truncate(start);
                        out.references.truncate(first);
                    }
                    out.members.push(listed.then_some((start..out.rows.len(), first..out.references.len())));
                }
                out
            })
            .collect();
        Self { chunks }
    }

    #[inline]
    pub fn member(&self, member: usize) -> Option<Member<'_, 'table>> {
        let chunk = self.chunks.get(member / CHUNK)?;
        let (rows, references) = chunk.members.get(member % CHUNK)?.clone()?;
        Some((&chunk.rows[rows], &chunk.references[references]))
    }
}

/// A member's symbols, their metadata and their table entries.
type Symbols<'a, 'link, 'table> = (LazyRows<'link>, &'a [GsymMeta], &'a [Option<EntryRef<'table>>]);

/// False if a definition that something may ask for has no entry.
fn list<'table>(
    lazy: &LazyTable,
    (symbols, metadata, resolved): Symbols<'_, '_, 'table>,
    out: &mut Chunk<'table>,
) -> bool {
    for (index, &entry) in resolved.iter().enumerate() {
        // The metadata of an archive scan has the kind, and spares building
        // the symbols of members that are never extracted.
        let kind = metadata.get(index).and_then(GsymMeta::lazy_kind).unwrap_or_else(|| symbols[index].kind());
        let state = match kind {
            LazyKind::Common => Definition::Common,
            LazyKind::Def => Definition::Weak,
            LazyKind::StrongDef => Definition::Real,
            LazyKind::StrongUndef => {
                out.references.push(index as u32);
                continue;
            }
            LazyKind::WeakUndef => continue,
        };
        if state == Definition::Common {
            out.references.push(index as u32);
        }
        match entry {
            Some(entry) => out.rows.push((entry, state)),
            None if metadata.get(index).is_some_and(|meta| lazy.definition_is_unused(meta)) => {}
            None => return false,
        }
    }
    true
}
