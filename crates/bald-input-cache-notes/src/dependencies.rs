//! Input-report order survives parallel loading and cached relinks.
use bald_par::Mutex;
use rustc_hash::{FxHashMap, FxHashSet};
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// Disabled reporting allocates nothing and never acquires a lock.
#[derive(Clone)]
pub struct Ledger(Option<Arc<Mutex<State>>>);

/// What the inputs held that can be read only once, by the paths that a [`Ledger`] has.
#[derive(Default)]
pub struct Piped<'link>(Mutex<Vec<(PathBuf, &'link [u8])>>);

impl<'link> Piped<'link> {
    pub fn record(&self, path: &Path, bytes: &'link [u8]) {
        self.0.with(|piped| piped.push((path.to_path_buf(), bytes)));
    }

    pub fn all(&self) -> Vec<(PathBuf, &'link [u8])> {
        self.0.with(|piped| piped.clone())
    }
}

std::thread_local! {
    /// What this thread records while `Ledger::deferring` runs.
    static DEFERRED: std::cell::RefCell<Option<Vec<PathBuf>>> = const { std::cell::RefCell::new(None) };
}

/// Field order is the dependency report order. Keep unranked paths
/// last, with the path itself breaking ties in the snapshot.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Position {
    batch: usize,
    input: usize,
    sequence: usize,
}
impl Position {
    const UNRANKED: Self = Self { batch: usize::MAX, input: usize::MAX, sequence: usize::MAX };

    fn observed((batch, input): (usize, usize), sequence: usize) -> Self {
        Self { batch, input, sequence }
    }
    fn restored(batch: usize, sequence: usize) -> Self {
        Self { batch, input: 0, sequence }
    }
}

#[derive(Default)]
struct State {
    paths: Vec<PathBuf>,
    next_batch: usize,
    groups: FxHashMap<(usize, usize), usize>,
    positions: FxHashMap<PathBuf, Position>,
    /// Bumped whenever recorded paths change other than by appending.
    rewrites: u64,
}

impl Ledger {
    pub fn new(enabled: bool) -> Self {
        Self(enabled.then(|| Arc::new(Mutex::default())))
    }

    fn with_state<R>(&self, f: impl FnOnce(&mut State) -> R + Send) -> Option<R> {
        self.0.as_ref().map(|state| state.with(f))
    }

    pub fn record(&self, path: &Path) {
        if let Some(state) = &self.0
            && DEFERRED
                .with_borrow_mut(|deferred| deferred.as_mut().map(|paths| paths.push(path.to_path_buf())))
                .is_none()
        {
            state.with(|state| state.paths.push(path.to_path_buf()));
        }
    }

    /// [`Self::record`] each of `paths`, which it need not copy.
    pub fn record_all(&self, mut paths: Vec<PathBuf>) {
        if let Some(state) = &self.0
            && !paths.is_empty()
            && DEFERRED.with_borrow_mut(|deferred| deferred.as_mut().map(|all| all.append(&mut paths))).is_none()
        {
            state.with(|state| state.paths.append(&mut paths));
        }
    }

    /// The paths recorded since `cursor` last read them, unordered and
    /// possibly repeated, and whether the reader must first forget what it
    /// read before: true when earlier entries have changed since (and for a
    /// new cursor), the paths then being all of them.
    pub fn paths_since(&self, cursor: &mut Option<(u64, usize)>) -> (bool, Vec<PathBuf>) {
        let Some(state) = &self.0 else {
            return (cursor.replace((0, 0)).is_none(), Vec::new());
        };
        state.with(|state| {
            let (restart, from) = match *cursor {
                Some((rewrites, read)) if rewrites == state.rewrites => (false, read),
                _ => (true, 0),
            };
            *cursor = Some((state.rewrites, state.paths.len()));
            (restart, state.paths[from..].to_vec())
        })
    }

    /// Run a read ahead of its input's selection, returning what it would
    /// `record` instead, for its user to `record` once the input is used:
    /// reports then list used inputs only, in the order they were used.
    pub fn deferring<R>(&self, read: impl FnOnce() -> R) -> (R, Vec<PathBuf>) {
        struct Restore(Option<Vec<PathBuf>>);
        impl Drop for Restore {
            fn drop(&mut self) {
                DEFERRED.set(self.0.take());
            }
        }
        if self.0.is_none() {
            return (read(), Vec::new());
        }
        let restore = Restore(DEFERRED.replace(Some(Vec::new())));
        let result = read();
        let deferred = DEFERRED.with_borrow_mut(Option::take).unwrap_or_default();
        drop(restore);
        (result, deferred)
    }

    pub fn begin_batch(&self) -> usize {
        self.with_state(|state| {
            let batch = state.next_batch;
            state.next_batch += 1;
            batch
        })
        .unwrap_or(0)
    }

    /// Each top-level input expands serially, including its nested scripts.
    /// Order groups by input position, then paths by their group's sequence.
    pub fn note(&self, path: &Path, group: (usize, usize)) {
        self.with_state(|state| {
            let sequence = state.groups.entry(group).or_default();
            let position = Position::observed(group, *sequence);
            *sequence += 1;
            state.positions.entry(path.to_path_buf()).and_modify(|old| *old = (*old).min(position)).or_insert(position);
        });
    }

    pub fn restore(&self, data: &[u8], at: usize) {
        let Some(state) = &self.0 else {
            return;
        };
        let Some(notes) = crate::DecodedCacheNotes::decode(data, at) else {
            return;
        };
        state.with(|state| Self::restore_notes(state, notes, data, at));
    }

    fn restore_notes(state: &mut State, notes: crate::DecodedCacheNotes<'_>, data: &[u8], at: usize) {
        state.rewrites += 1;
        // A full link lists its inputs, not the toolchain it checked.
        let tools = crate::null_only::tools(data, at);
        let paths = notes
            .into_notes()
            .filter(|note| !tools.contains(note.path.as_bytes()))
            .map(|note| PathBuf::from(note.path));
        if state.positions.is_empty() {
            // A null link or patch already has a completely ordered ledger.
            // Put it before discovery probes; avoid per-path locks, position
            // hashes and sorting on this fast path.
            let mut restored: Vec<_> = paths.collect();
            restored.append(&mut state.paths);
            state.paths = restored;
        } else {
            let batch = state.next_batch;
            state.next_batch += 1;
            for (sequence, path) in paths.enumerate() {
                state.positions.entry(path.clone()).or_insert(Position::restored(batch, sequence));
                state.paths.push(path);
            }
        }
    }

    pub fn forget(&self, paths: &[PathBuf]) {
        self.with_state(|state| {
            state.rewrites += 1;
            state.paths.retain(|path| !paths.contains(path));
        });
    }

    pub fn snapshot(&self) -> Vec<PathBuf> {
        self.with_state(Self::snapshot_of).unwrap_or_default()
    }

    fn snapshot_of(state: &mut State) -> Vec<PathBuf> {
        let mut seen = FxHashSet::default();
        let unique = state.paths.iter().filter(|path| seen.insert(*path));
        // Other formats retain their serial open order. Restoring an ELF
        // ledger gives paths the same positions as its original full link.
        if state.positions.is_empty() {
            return unique.cloned().collect();
        }
        // No ordering is needed for fewer than two unique paths.
        let mut unique = unique;
        let Some(first) = unique.next() else {
            return Vec::new();
        };
        let Some(second) = unique.next() else {
            return vec![first.clone()];
        };
        // Resolve each unique path's rank once, before sorting. Comparisons
        // then read integer keys instead of hashing and normalizing both
        // paths repeatedly. Borrow until the final output order is known.
        let mut ranked: Vec<_> = [first, second]
            .into_iter()
            .chain(unique)
            .map(|path| {
                let position = state.positions.get(path).copied().unwrap_or(Position::UNRANKED);
                (position, path)
            })
            .collect();
        ranked.sort_unstable();
        ranked.into_iter().map(|(_, path)| path.clone()).collect()
    }
}
