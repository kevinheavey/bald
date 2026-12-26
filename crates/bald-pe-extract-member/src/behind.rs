//! COMDAT classification behind the walk, by the workers it leaves idle.
use bald_pe_extract_types::ParsedCoff;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed};

/// Objects whose COMDAT roles to work out ([`bald_pe_comdat::classify_ahead`])
/// while the walk goes on.
///
/// Each worker goes from object to object, and between them takes what the
/// walk queues in parallel: with a job for each few objects, those would go
/// first, the walk waiting for all of them.
pub struct Behind<'a> {
    /// The name table that the objects' IDs are of.
    table: u64,
    objects: bald_par::Mutex<Vec<ParsedCoff<'a>>>,
    /// Workers asked for that have not found the objects taken.
    workers: AtomicUsize,
    /// Whether the walk may wait for parallel work: a worker waiting for some
    /// must not start on the objects, as it would stay with them.
    held: AtomicBool,
}

impl<'a> Behind<'a> {
    pub fn new(table: u64) -> Self {
        Self { table, objects: Default::default(), workers: AtomicUsize::new(0), held: AtomicBool::new(false) }
    }

    /// Add `objects`.
    pub fn add(&self, mut objects: Vec<ParsedCoff<'a>>) {
        if !objects.is_empty() {
            self.objects.with(|all| all.append(&mut objects));
        }
    }

    /// The walk may wait for parallel work from now on.
    pub fn hold(&self) {
        self.held.store(true, Relaxed);
    }

    /// The walk goes on alone: have every other worker take objects.
    pub fn resume<'s>(&'s self, scope: bald_par::Scope<'_, 's>)
    where
        'a: 's,
    {
        self.held.store(false, Relaxed);
        let wanted = rayon::current_num_threads();
        if self.workers.load(Relaxed) < wanted && self.objects.with(|objects| !objects.is_empty()) {
            for _ in self.workers.swap(wanted, Relaxed)..wanted {
                scope.spawn(|par, _| self.work(par));
            }
        }
    }

    fn work(&self, par: &bald_par::Par) {
        const TAKE: usize = 4;
        if !self.held.load(Relaxed) {
            loop {
                let taken = self.objects.with(|objects| objects.split_off(objects.len().saturating_sub(TAKE)));
                if taken.is_empty() {
                    break;
                }
                taken.iter().for_each(|object| bald_pe_comdat::classify_ahead(object, self.table));
                par.yield_now();
            }
        }
        self.workers.fetch_sub(1, Relaxed);
    }
}
