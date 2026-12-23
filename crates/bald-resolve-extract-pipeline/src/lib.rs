//! The serial drain of archive extraction, with each member it extracts
//! parsed ahead on the pool when the link parses members early.
use anyhow::Result;
use bald_input_materialize::PreParsed;
use bald_input_types::{FileId, ObjectFile};
use bald_performance_policy::extraction::PRODUCTION as EXTRACTION;
use bald_resolve_extract_chosen::Chosen;
use bald_resolve_extract_drain::DrainState;
use bald_resolve_extract_members::ResolvedMembers;
use bald_resolve_extract_types::{ExtractionInput, ExtractionView, WhyExtract};
use bald_resolve_extract_walks::lists::MemberLists;
use bald_resolve_extract_worklist::Worklist;
use std::{
    cell::Cell,
    sync::atomic::{AtomicBool, Ordering},
};

/// Called with each archive member parsed ahead of its selection, on the
/// worker that parsed it (`bald_resolve_extract::OnParsed`).
type OnParsed<'a, 'link> = dyn Fn(&bald_par::Par, usize, &'link ObjectFile<'link>) + Sync + 'a;
/// The early parses of a drain, and where it reports what it extracts.
pub struct Pipeline<'a, 'link, 'table> {
    pub pre: Option<&'a PreParsed<'link>>,
    pub parsed_scheduled: &'a [AtomicBool],
    pub archive_bytes: usize,
    pub on_parsed: Option<&'a OnParsed<'a, 'link>>,
    pub why: Option<&'a mut Vec<WhyExtract<'link>>>,
    pub chosen: &'a mut Chosen<'link>,
    pub definitions: Option<&'a MemberLists<'table>>,
}
#[expect(clippy::too_many_arguments, reason = "the drain's inputs, and the Par its parses run in")]
pub fn drain_with_pipeline<'link, 'table, T, R>(
    par: &bald_par::Par,
    storage: &'link bald_input_storage::LinkStorage,
    files: &[T],
    resolved: &ResolvedMembers<'_, 'link, 'table>,
    rename: &R,
    want_why: bool,
    pipeline: Pipeline<'_, 'link, 'table>,
    worklist: &mut Worklist<'link, 'table>,
) -> Result<()>
where
    T: ExtractionInput<'link>,
    R: Fn(&[u8]) -> Option<&'link [u8]> + Sync,
{
    let Pipeline { pre, parsed_scheduled, archive_bytes, on_parsed, why, chosen, definitions } = pipeline;
    match pre {
        Some(parsed) => par.scope(|par, scope| {
            let spawned = Cell::new(false);
            let schedule = |member: usize, name: &'link str, data: &'link [u8]| {
                if EXTRACTION.spawn_parsed_member(archive_bytes, data.len())
                    && parsed_scheduled[member]
                        .compare_exchange(false, true, Ordering::Relaxed, Ordering::Relaxed)
                        .is_ok()
                {
                    spawned.set(true);
                    scope.spawn(move |par, _| {
                        if let Some(object) = parsed.fill(
                            par,
                            storage,
                            member,
                            name,
                            data,
                            (files[member].archive_name_len(), files[member].rank()),
                        ) && let Some(analyze) = on_parsed
                        {
                            analyze(par, member, object);
                        }
                    });
                }
            };
            if chosen.lld_order() && worklist.lazy.is_partitioned() {
                for entry in &worklist.queue {
                    let Some(member) = entry.member.map(|member| member.index()) else {
                        continue;
                    };
                    if let ExtractionView::Summary { name, data, lazy: true, .. } = files[member].extraction_view() {
                        schedule(member, name, data);
                    }
                }
            }
            drain(par, files, resolved, rename, want_why, (why, chosen, definitions), worklist, &spawned, schedule)
        }),
        None => drain(
            par,
            files,
            resolved,
            rename,
            want_why,
            (why, chosen, definitions),
            worklist,
            &Cell::new(false),
            |_, _, _| {},
        ),
    }
}
#[expect(clippy::too_many_arguments, reason = "the drain keeps its tables, reporting and pool choice explicit")]
fn drain<'link, 'table, T, R, S>(
    par: &bald_par::Par,
    files: &[T],
    resolved: &ResolvedMembers<'_, 'link, 'table>,
    rename: &R,
    want_why: bool,
    (mut why, chosen, definitions): (
        Option<&mut Vec<WhyExtract<'link>>>,
        &mut Chosen<'link>,
        Option<&MemberLists<'table>>,
    ),
    worklist: &mut Worklist<'link, 'table>,
    own_pool: &Cell<bool>,
    spawn: S,
) -> Result<()>
where
    T: ExtractionInput<'link>,
    R: Fn(&[u8]) -> Option<&'link [u8]> + Sync,
    S: FnMut(usize, &'link str, &'link [u8]),
{
    // Scheduling a parse is idempotent: early starts and extraction share it.
    let spawn = std::cell::RefCell::new(spawn);
    let schedule = |member: usize| {
        if let ExtractionView::Summary { name, data, lazy: true, .. } = files[member].extraction_view() {
            (spawn.borrow_mut())(member, name, data);
        }
    };
    let members = |index: usize| match files[index].extraction_view() {
        ExtractionView::Summary { syms, meta, lazy: true, .. } => Some((syms.rows(), meta, resolved.member(index))),
        ExtractionView::Object(_) | ExtractionView::Summary { .. } | ExtractionView::Dso(_) => None,
    };
    let mut on_extract = |member: usize, cause: Option<bald_resolve_extract_queue::Cause<'link>>| {
        worklist.order.push(member);
        if let Some((_, bald_resolve_extract_types::WhyReferrer::File(file))) = cause
            && worklist.drawing.last() != Some(&file.index())
        {
            worklist.drawing.push(file.index());
        }
        if let Some(records) = why.as_deref_mut()
            && let Some((symbol, referrer)) = cause
        {
            records.push(WhyExtract { member: FileId::from_usize_unchecked(member), referrer, symbol });
        }
        schedule(member);
    };
    // lld's member set without lld's order, when that can be proved.
    let summaries = |index: usize| match files[index].extraction_view() {
        ExtractionView::Summary { syms, lazy: true, .. } => Some(syms),
        ExtractionView::Object(_) | ExtractionView::Summary { .. } | ExtractionView::Dso(_) => None,
    };
    if {
        bald_resolve_extract_unordered::drain(
            par,
            worklist.lazy,
            chosen,
            (&members, &summaries),
            rename,
            want_why,
            (&worklist.queue, &worklist.causes),
            &mut worklist.live,
            (&worklist.read_definitions, Some(&mut |member| schedule(member))),
            &mut on_extract,
        )
    }? {
        return Ok(());
    }
    let drained = bald_resolve_extract_drain::drain(
        par,
        &members,
        rename,
        want_why,
        DrainState {
            lazy: worklist.lazy,
            queue: &mut worklist.queue,
            causes: &mut worklist.causes,
            live: &mut worklist.live,
            chosen,
            own_pool,
            read_definitions: &worklist.read_definitions,
            definitions,
        },
        on_extract,
    );
    // A verified plan must match what the ordered drain loaded.
    bald_resolve_extract_unordered::check_plan(&worklist.live);
    drained
}
