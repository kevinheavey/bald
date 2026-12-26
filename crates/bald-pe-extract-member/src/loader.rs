//! The loader of an lld-link walk.
use crate::ahead::{MakeEntry, take_run};
use crate::behind::Behind;
use crate::{Caches, Inputs, Member, QueueLoad, queue_load};
use anyhow::Result;
use bald_archive_extract::Frontier;
use bald_pe_extract_queue as queue;
use bald_pe_extract_walk::{Loaded, WalkMut};

/// Where a walk that may be resumed keeps its loads: the objects and imports
/// before it, and how many libraries have their requesters.
pub struct Keep<'a> {
    pub base: (usize, usize),
    pub requesters: usize,
    /// The loads up to the first object that requests a library not loaded.
    pub taken: Option<Loaded<'a>>,
}

/// Loads members into `walk`, the queue entries of new ones made by `entry`.
pub struct Loader<'c, 'k, 'l, 'a, 's, 'e, 'p, 'i, 'w> {
    pub par: &'p bald_par::Par,
    pub walk: &'w mut WalkMut<'k, 'a>,
    pub inputs: &'i Inputs<'i, 'a>,
    pub caches: &'w mut Caches<'c, 'l, 'a>,
    pub entry: &'e MakeEntry<'e, 'a>,
    pub keep: Option<&'w mut Keep<'a>>,
    /// Where to classify objects while the walk goes on.
    pub behind: (bald_par::Scope<'w, 's>, &'s Behind<'a>),
}

impl<'a: 's, 's> queue::Load for Loader<'_, '_, '_, 'a, 's, '_, '_, '_, '_> {
    type Loaded = QueueLoad;

    fn load(&mut self, member: Member, reason: &usize, frontier: &Frontier<'_>) -> Result<QueueLoad> {
        let step = (member, *reason, frontier);
        let (scope, behind) = self.behind;
        behind.hold();
        let loaded = queue_load(self.par, self.walk, (self.inputs, &mut *self.caches), self.entry, step)?;
        if let Some(keep) = self.keep.as_deref_mut()
            && let QueueLoad::LoadedObject(entry, _) = &loaded
            && entry.requests_unloaded
            && keep.taken.is_none()
        {
            keep.taken = Some(Loaded::new(self.walk.view(keep.base, keep.requesters)));
        }
        behind.add(std::mem::take(&mut self.caches.ahead.behind));
        behind.resume(scope);
        Ok(loaded)
    }

    fn load_run(&mut self, members: &[(Member, usize)], stop: bool) -> Vec<queue::Loaded> {
        let stop = stop || self.keep.as_ref().is_some_and(|keep| keep.taken.is_none());
        self.behind.1.hold();
        take_run(self.par, self.walk, (self.inputs, &mut *self.caches), members, |parsed| {
            stop && parsed.requests_unloaded
        })
    }
}
