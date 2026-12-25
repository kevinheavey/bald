//! Symbol walks shared by speculative and ordered archive extraction.

use anyhow::Result;
use bald_input_types::{FileId, GsymMeta, LazySym};
use bald_resolve_extract_chosen::{Chosen, MemberSymbols};
use bald_resolve_extract_queue::{Cause, QueueEntry, defines};
use bald_resolve_extract_types::WhyReferrer;
use bald_resolve_lazy_table::Definition;
use bald_resolve_lazy_table::{EntryRef, LazyTable};

/// What the ordered drain keeps, in `A` and `B`, of the definitions a member
/// raises. Aeneas cannot translate an implementor that holds `&mut` borrows.
pub trait Record<'table, A, B> {
    fn record(&self, a: &mut A, b: &mut B, entry: EntryRef<'table>, state: Definition);
}
impl<'table, A, B, F: Fn(&mut A, &mut B, EntryRef<'table>, Definition)> Record<'table, A, B> for F {
    #[inline]
    fn record(&self, a: &mut A, b: &mut B, entry: EntryRef<'table>, state: Definition) {
        self(a, b, entry, state);
    }
}
struct Nothing;
impl Record<'_, (), ()> for Nothing {
    #[inline]
    fn record(&self, (): &mut (), (): &mut (), _: EntryRef<'_>, _: Definition) {}
}

/// Raise every definition state a member contributes.
pub fn raise_definitions(lazy: &LazyTable, symbols: MemberSymbols<'_, '_, '_>) -> Result<()> {
    raise_with::<false, false, _, _, _>(lazy, symbols, &Nothing, &mut (), &mut ())
}

/// Distinct members in a speculative segment can define the same name.
/// Publish the maximum definition for both resolved and plain aliases.
pub fn raise_shared_definitions(lazy: &LazyTable, symbols: MemberSymbols<'_, '_, '_>) -> Result<()> {
    raise_with::<true, false, _, _, _>(lazy, symbols, &Nothing, &mut (), &mut ())
}

/// Record multiply provided definitions during the mandatory state walk.
/// This bookkeeping is read only by the next ordered queue pop, so it can
/// share this walk without changing reference processing within the member.
pub fn raise_and_record_definitions<'table, A, B>(
    lazy: &'table LazyTable,
    symbols: MemberSymbols<'_, '_, 'table>,
    record: &impl Record<'table, A, B>,
    a: &mut A,
    b: &mut B,
) -> Result<()> {
    raise_with::<false, true, _, _, _>(lazy, symbols, record, a, b)
}

/// [`raise_and_record_definitions`] from the member's listed definitions.
pub fn raise_and_record_listed<'table, A, B>(
    lazy: &'table LazyTable,
    definitions: &[(EntryRef<'table>, Definition)],
    record: &impl Record<'table, A, B>,
    a: &mut A,
    b: &mut B,
) {
    for (index, &(entry, state)) in definitions.iter().enumerate() {
        if let Some((ahead, _)) = definitions.get(index + 8) {
            ahead.prefetch(lazy);
        }
        entry.raise_definition(lazy, state);
        if entry.multi() || entry.dup() {
            record.record(a, b, entry, state);
        }
        if let Some(plain) = entry.default_plain(lazy)
            && (plain.multi() || plain.dup())
        {
            record.record(a, b, plain, state);
        }
    }
}

#[inline]
fn raise_with<'table, const SHARED: bool, const RECORD: bool, A, B, R: Record<'table, A, B>>(
    lazy: &'table LazyTable,
    (symbols, metadata, resolved): MemberSymbols<'_, '_, 'table>,
    record: &R,
    a: &mut A,
    b: &mut B,
) -> Result<()> {
    for (index, (symbol, &entry)) in symbols.iter().zip(resolved).enumerate() {
        if let Some(Some(ahead)) = resolved.get(index + 8) {
            ahead.prefetch(lazy);
        }
        let Some(state) = defines(symbol) else {
            continue;
        };
        let Some(entry) = entry else {
            if metadata.get(index).is_some_and(|meta| lazy.definition_is_unused(meta)) {
                continue;
            }
            return Err(missing_lazy_definition());
        };
        // Real is the maximum. Once observed it cannot be displaced, and
        // storing it cannot lower either alias even if another worker races.
        // Weaker definitions must atomically compare against every writer.
        if SHARED && !matches!(state, Definition::Real) {
            entry.raise_definition_shared(lazy, state);
        } else {
            entry.raise_definition(lazy, state);
        }
        if RECORD {
            if entry.multi() || entry.dup() {
                record.record(a, b, entry, state);
            }
            if let Some(plain) = entry.default_plain(lazy)
                && (plain.multi() || plain.dup())
            {
                record.record(a, b, plain, state);
            }
        }
    }
    Ok(())
}

/// Append a member's references in symbol order. GNU callers raise all definitions first;
/// LLD callers fuse that work into this walk and settle references afterwards.
#[expect(
    clippy::too_many_arguments,
    reason = "append into the drain's existing queue without allocating temporary vectors"
)]
#[inline]
pub fn append_references<'link, 'table, const LLD: bool, R>(
    lazy: &LazyTable,
    chosen: &Chosen,
    symbols: MemberSymbols<'_, 'link, 'table>,
    rename: &R,
    want_why: bool,
    member: usize,
    live: &[bool],
    entries: &mut Vec<QueueEntry<'table>>,
    member_causes: &mut Vec<Cause<'link>>,
) -> Result<()>
where
    R: Fn(&[u8]) -> Option<&'link [u8]>,
{
    let rows = 0..symbols.0.len().min(symbols.2.len());
    append_rows::<LLD, _>(lazy, chosen, symbols, rows, rename, want_why, member, live, entries, member_causes)
}

/// [`append_references`] of the symbols at `rows`, in order: for a GNU
/// caller they need only include every strong reference and common.
#[expect(
    clippy::too_many_arguments,
    reason = "append into the drain's existing queue without allocating temporary vectors"
)]
pub fn append_rows<'link, 'table, const LLD: bool, R>(
    lazy: &LazyTable,
    chosen: &Chosen,
    (symbols, metadata, resolved): MemberSymbols<'_, 'link, 'table>,
    rows: impl Iterator<Item = usize>,
    rename: &R,
    want_why: bool,
    member: usize,
    live: &[bool],
    entries: &mut Vec<QueueEntry<'table>>,
    member_causes: &mut Vec<Cause<'link>>,
) -> Result<()>
where
    R: Fn(&[u8]) -> Option<&'link [u8]>,
{
    let referrer = WhyReferrer::File(FileId::from_usize_unchecked(member));
    for index in rows {
        let (symbol, entry) = (&symbols[index], resolved[index]);
        // Ordered extraction processes these references only after this entire
        // walk. A definition later in this member settles any earlier queued
        // self-reference at pop, including aliases introduced by --wrap.
        if LLD && let Some(state) = defines(symbol) {
            if entry.is_none() && metadata.get(index).is_some_and(|m| lazy.definition_is_unused(m)) {
                continue;
            }
            entry.ok_or_else(missing_lazy_definition)?.raise_definition(lazy, state);
        }
        match *symbol {
            LazySym::StrongUndef(name) => {
                let Some(entry) = entry else {
                    continue;
                };
                let local = || metadata.get(index).is_some_and(|meta| meta.flags & GsymMeta::LOCAL_REFERENCE != 0);
                let unmet = entry.unmet(lazy, local);
                // Only GNU ld's scan needs these noted.
                let gnu = !LLD;
                if entry.dup() && gnu && !chosen.in_order() {
                    let reference = QueueEntry::picked(entry, lazy.pick(entry, member));
                    chosen.note_dup(lazy.order(), &reference, member, (!unmet, live));
                }
                if !unmet {
                    if entry.multi() && gnu {
                        chosen.note_defined(lazy, entry, member);
                    }
                    continue;
                }
                if gnu && chosen.group_shadow(lazy.order(), entry, member, local) {
                    continue;
                }
                // The ordered drain must keep rejecting shared definitions.
                let Some(reference) = QueueEntry::from_member(lazy, entry, member, live, LLD && local()) else {
                    continue;
                };
                entries.push(reference);
                if want_why {
                    member_causes.push((rename(name).unwrap_or(name), referrer));
                }
            }
            LazySym::Common(name) => {
                // raise_definitions already proved the entry exists.
                // GNU ld scans no archive it has passed for the upgrade.
                if let Some(entry) = entry {
                    if entry.dup() {
                        chosen.contest();
                    }
                    let upgrade = lazy.pick_strong(entry, member);
                    entries.push(QueueEntry {
                        member: upgrade.filter(|upgrade| {
                            let order = lazy.order();
                            !order.common_backward(upgrade.index(), member)
                                && !chosen.upgrade_blocked(order, entry, member, upgrade.index())
                        }),
                        ..QueueEntry::new::<true>(lazy, entry)
                    });
                    if want_why {
                        member_causes.push((name, referrer));
                    }
                }
            }
            LazySym::WeakUndef(_) | LazySym::Def(_) | LazySym::StrongDef(_) => {}
        }
    }
    Ok(())
}

#[cold]
#[inline(never)]
fn missing_lazy_definition() -> anyhow::Error {
    bald_error::internal("lazy definition is missing from its extraction table")
}
