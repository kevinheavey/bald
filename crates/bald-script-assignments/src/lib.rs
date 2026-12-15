pub mod cli;
use bald_par::Once;
use bald_script_expr::{Assign, AssignId};
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::Arc;

pub mod commands;
pub mod parsed;

/// Ordinary definitions retain document-order PROVIDE semantics. GNU OVERLAY
/// boundaries are fallbacks: user definitions win, otherwise the last generated
/// sanitized-name collision wins, even across appended scripts.
pub fn effective<'a, I>(assignments: I) -> impl Iterator<Item = &'a Assign>
where
    I: Iterator<Item = &'a Assign> + Clone,
{
    effective_cached(assignments, None)
}

fn effective_cached<'a, I>(
    assignments: I,
    cache: Option<&'a Once<Arc<FxHashSet<AssignId>>>>,
) -> impl Iterator<Item = &'a Assign>
where
    I: Iterator<Item = &'a Assign> + Clone,
{
    Effective {
        preceding: assignments.clone(),
        all: assignments.clone(),
        assignments,
        seen: FxHashSet::default(),
        overlays: None,
        cache,
    }
}

struct Effective<'a, I> {
    assignments: I,
    preceding: I,
    all: I,
    seen: FxHashSet<&'a [u8]>,
    overlays: Option<Arc<FxHashSet<AssignId>>>,
    cache: Option<&'a Once<Arc<FxHashSet<AssignId>>>>,
}

impl<'a, I: Iterator<Item = &'a Assign> + Clone> Iterator for Effective<'a, I> {
    type Item = &'a Assign;

    #[inline(always)]
    fn next(&mut self) -> Option<Self::Item> {
        loop {
            let assignment = self.assignments.next()?;
            if !assignment.provide {
                return Some(assignment);
            }
            if assignment.overlay_boundary {
                if self.overlay_selected(assignment.id) {
                    return Some(assignment);
                }
            } else if let (assignment, true) = self.next_provide() {
                return Some(assignment);
            }
        }
    }
}

impl<'a, I: Iterator<Item = &'a Assign> + Clone> Effective<'a, I> {
    #[cold]
    fn overlay_selected(&mut self, id: AssignId) -> bool {
        let selected = self.overlays.get_or_insert_with(|| {
            self.cache.map_or_else(
                || Arc::new(selection(self.all.clone())),
                |cache| {
                    // Built outside the cell: the walk's iterator need not be
                    // `Send`. Racing callers build the same set; the first wins.
                    if cache.get().is_none() {
                        let _ = cache.set(Arc::new(selection(self.all.clone())));
                    }
                    Arc::clone(cache.wait())
                },
            )
        });
        selected.contains(&id)
    }

    // The main cursor requests this once per ordinary PROVIDE. Stop at the
    // same event here, avoiding hashing the suffix after the last PROVIDE.
    #[cold]
    fn next_provide(&mut self) -> (&'a Assign, bool) {
        for prior in self.preceding.by_ref() {
            if prior.overlay_boundary {
                continue;
            }
            let first = self.seen.insert(prior.name.as_bytes());
            if prior.provide {
                return (prior, first);
            }
        }
        unreachable!("cloned iterators visit the same PROVIDEs")
    }
}

fn selection<'a, I>(all: I) -> FxHashSet<AssignId>
where
    I: Iterator<Item = &'a Assign> + Clone,
{
    let mut selected = FxHashMap::default();
    let mut prefix: Option<&[u8]> = None;
    for item in all.clone().filter(|item| item.overlay_boundary) {
        let name = item.name.as_bytes();
        selected.insert(name, Some(item.id));
        prefix = Some(match prefix {
            None => name,
            Some(prior) => &prior[..prior.iter().zip(name).take_while(|(a, b)| a == b).count()],
        });
    }
    let prefix = prefix.unwrap_or_default();
    // Only generated names can collide. Ordinary assignments outside
    // their common prefix need no hashing or lookups at all.
    for item in all.clone().filter(|item| !item.overlay_boundary) {
        let name = item.name.as_bytes();
        if (prefix.is_empty() || name.first() == prefix.first() && name.starts_with(prefix))
            && let Some(entry) = selected.get_mut(name)
        {
            *entry = None;
        }
    }
    selected.into_values().flatten().collect()
}
