//! Attempts that keep being refused are spaced out.
//!
//! After three costly refusals in a row (50 ms, or a sixteenth of the last
//! link in full if that is less, counting a sixth of that link for what a
//! refused link keeps for nothing), the next
//! four links are not tried; refused again, the next eight, and so on to 64.
//! A patch that is made starts the count again, unless it took longer than
//! the last full link: then it counts as a refusal. An attempt that took
//! twice what the full link does is spaced out at once.
//!
//! A cheap refusal on changed-input size or count allows the next ELF
//! edit to check its own budget during the first two pauses. These
//! pauses already pay for keeping the full patch records. A link that
//! is resting still skips the work.
//!
//! And an edit as large as one whose patch took longer than the link in
//! full is not tried: what a patch costs for its size is the project's (a
//! unity build's objects of thousands of sections, 40 ms a MiB where
//! another's take 8), and no fixed share of the image tells it. The
//! smallest such edit is remembered; every 32nd link it would stop is
//! tried all the same, and one that then wins forgets it.
//!
//! A patch's time is measured less what the whole machine spent stalled on
//! I/O or memory meanwhile: a patch that waited on a flushing disk is no
//! loss.
//!
//! Mach-O and MinGW PE patches are spaced and rest the same way, by the
//! same record ([`attempt`]). Their refusals for what the edit is (see
//! [`Attempt::foreseen`]) rest after two in a row, and cost enough at a
//! quarter of a short link in full. A resting Mach-O link that is patched
//! in place ends the rest ([`Record::served`]).
use bald_par::Mutex;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

/// A refusal sooner than this costs a link too little to count.
const COSTLY: Duration = Duration::from_millis(50);

/// Where the link in full is known, a sixteenth of it costs that link
/// enough, but not less than this: a link of 110 ms (wild's debug build)
/// paid 15 to 36 ms for each of eight refusals in a row, none of which
/// counted (each measured from the attempt's start: 12 to 30 ms).
const QUICK: Duration = Duration::from_millis(5);

/// What a refusal for what an edit's moved code or data reaches says.
const REACHES: &str = " reaches ";

/// `BALD_INTERNAL_REPLACE_SPACING=eager`: every refusal counts, however soon it
/// came. Links of test programs take a few milliseconds, and none of their
/// refusals would space anything: so a fuzzer has links that are not
/// tried, that rest, and that keep what the next one patches.
fn eager() -> bool {
    bald_env::replace_spacing() == bald_env::ReplaceSpacing::Eager
}

use bald_elf_replace_counters::{GROUP, Outgrown, RESTED, RefusalBackoff, RemainingEdits, RetryPhase};

#[derive(Clone, Copy, Ord, PartialOrd, Eq, PartialEq, Default)]
struct EditKiB(u32);
struct ElapsedMillis(u32);
impl ElapsedMillis {
    fn duration(&self) -> Duration {
        Duration::from_millis(self.0.into())
    }
}

// A short pause still writes all the patch records. If its cause was
// the cheap changed-input budget, keep testing that budget. An older
// reader rejects the tagged countdown as out of bounds and tries sooner.
const CHECK_BUDGET: u32 = 1 << 31;

/// The refusals in a row a cache's links have met, and the links still to
/// pass before the next attempt.
pub struct Record {
    path: Option<PathBuf>,
    backoff: RefusalBackoff,
    budget: bool,
    /// What the last link in full took, in milliseconds; 0 if none is known.
    full: ElapsedMillis,
    /// The KiB of the smallest edit whose patch lost to the link in full
    /// (0 if none has), and the links not tried for being as large.
    lost: EditKiB,
    stopped: RetryPhase,
    /// The links still not to lay a thread-local template out again in:
    /// the last time one was to be, more objects read it than a patch
    /// lays out sooner than a link.
    template: RemainingEdits,
    /// The objects whose last edit reached more than a patch lays out
    /// sooner than a link (each by a hash of its key), grouped by that
    /// edit, and the edits of each still not to try.
    outgrown: Vec<Outgrown>,
}

impl Record {
    /// The record beside `cache`; none where `BALD_INTERNAL_REPLACE_SPACING=0`. What
    /// a link does must not follow from how long another took where links
    /// are compared with one another: a test suite turns this off.
    pub fn of(cache: Option<&Path>) -> Self {
        let spaced = bald_env::replace_spacing() != bald_env::ReplaceSpacing::Off;
        Self::at(cache.filter(|_| spaced))
    }

    fn at(cache: Option<&Path>) -> Self {
        let path = cache.map(|cache| bald_input_cache_io::side_file(cache, ".elf-refused"));
        // (A record of 12 bytes is one from before edits' sizes were kept.)
        let bytes = path
            .as_deref()
            .and_then(|path| bald_input_cache_io::read_regular(path).ok())
            .filter(|bytes| [12, 20].contains(&bytes.len()) || bytes.len() >= 24 && bytes.len() % 12 == 0);
        let word = |at: usize| {
            bytes.as_deref().and_then(|bytes| bytes.get(at..at + 4)?.try_into().ok()).map(u32::from_le_bytes)
        };
        let [refused, skip, full, lost, stopped, template] = [0, 4, 8, 12, 16, 20].map(|at| word(at).unwrap_or(0));
        // No legitimate countdown can exceed its original pause.
        let marked = (3..RESTED).contains(&refused) && skip & CHECK_BUDGET != 0;
        let backoff = RefusalBackoff::decode(refused, if marked { skip & !CHECK_BUDGET } else { skip });
        let entry = |entry: &[u8; 12]| {
            let (object, left) = entry.split_at(8);
            Outgrown::decode(u64::from_le_bytes(object.try_into().ok()?), u32::from_le_bytes(left.try_into().ok()?))
        };
        let outgrown = bytes.as_deref().and_then(|bytes| bytes.get(24..)).unwrap_or_default();
        let outgrown = outgrown[outgrown.len().saturating_sub(GROUP * 12)..]
            .as_chunks::<12>()
            .0
            .iter()
            .filter_map(entry)
            .collect();
        Self {
            path,
            backoff,
            budget: marked && backoff.words().1 != 0,
            full: ElapsedMillis(full),
            lost: EditKiB(lost),
            stopped: RetryPhase::decode(stopped),
            template: RemainingEdits::decode(template),
            outgrown,
        }
    }

    fn write(&self) {
        if let Some(path) = &self.path {
            let (refused, skip) = self.backoff.words();
            let check = self.budget && (3..RESTED).contains(&refused) && skip != 0;
            let words = [
                self.backoff.word(),
                if check { skip | CHECK_BUDGET } else { skip },
                self.full.0,
                self.lost.0,
                self.stopped.word(),
                self.template.word(),
            ];
            let mut bytes = words.map(u32::to_le_bytes).concat();
            for outgrown in &self.outgrown {
                bytes.extend(outgrown.object.to_le_bytes().into_iter().chain(outgrown.word().to_le_bytes()));
            }
            let _ = bald_input_cache_io::write_regular(path, &bytes);
        }
    }

    /// Whether this link is one not to try that is not the last of them:
    /// such a link is made as one no patch is asked of, since what a link
    /// keeps for the next patch costs a sixth of the link on few cores. The
    /// last of them keeps it, for the link that is tried next. The link is
    /// counted where it would have been tried ([`rested`]).
    pub fn rests(&self) -> Option<u32> {
        let left = self
            .backoff
            .words()
            .1
            .checked_sub(1)
            .filter(|&left| left != 0 && self.backoff.words().0 >= if eager() { 3 } else { RESTED })?;
        RESTING.store(true, std::sync::atomic::Ordering::Relaxed);
        RESTS.store(true, std::sync::atomic::Ordering::Relaxed);
        Some(left)
    }

    /// Recheck the budget only while a short, inexpensive refusal waits.
    pub fn checks_budget(&self) -> bool {
        self.budget && !eager()
    }

    /// The inspector refused the edit before it reached placement. A
    /// cheap budget refusal during a pause only uses up the usual turn.
    pub fn inspected(mut self, took: Duration, budget: bool, retry: bool) {
        let quick = budget && self.full.0 != 0 && took < self.costly() && !eager();
        if retry {
            if self.budget && !quick {
                self.budget = false;
                self.write();
            }
            return;
        }
        self.budget = quick;
        self.refused(took)
    }

    /// Whether this link is one not to try: the refusals met, and the
    /// links left after it.
    pub fn skips(&mut self) -> Option<RefusalBackoff> {
        let wait = self.backoff.advance()?;
        self.write();
        Some(wait)
    }

    /// A thread-local template that changed is to be laid out again, with
    /// every object that has such data or reads it. Where that is refused
    /// in the end, finding so took the patch most of what a link takes,
    /// and the program's next such edit would find the same: the next 32
    /// are told so at once, unless this one's patch is made.
    pub fn template_tried(mut self) {
        TEMPLATE.store(true, std::sync::atomic::Ordering::Relaxed);
        self.template = RemainingEdits::FULL;
        self.write();
    }

    /// Whether this link's changed template is one not to lay out again,
    /// counting it.
    pub fn template_waits(mut self) -> bool {
        if !self.template.tick() {
            return false;
        }
        self.write();
        true
    }

    /// A link whose options no re-placing patch takes found no patch in
    /// place either: it was made in full, with a slot for each function to
    /// grow in and all a patch needs kept, for nothing. Such links are
    /// spaced as refused attempts are, whatever they took. One that is
    /// among those not to try, the last of them, is counted off.
    pub fn unserved(mut self) {
        if self.backoff.advance().is_none() {
            self.backoff.reject(false, false);
        }
        self.write();
    }

    /// Such a link was patched in place: the next are tried.
    pub fn served(mut self) {
        if self.backoff != RefusalBackoff::default() {
            self.backoff = RefusalBackoff::default();
            self.write();
        }
    }

    /// An attempt was refused after `took`, for `reason`. One refused late
    /// for what its edit reaches is of an object whose code is one section
    /// that moves whole (a build without `-ffunction-sections`): what
    /// refers into it is laid out with it, or the thread-local data it
    /// carries is. The object's next edit finds the same, while other
    /// objects as large usually patch fine: so it is the object that is
    /// remembered, for its next 32 edits. One refused soon is remembered
    /// too where it cost a quarter of the link in full: a small Rust
    /// program's edit that reaches too much is found so in 40 ms of a
    /// 110 ms link, every time it is edited. What a refusal costs counts
    /// what the refused link keeps for a patch, as for any refusal
    /// ([`Record::refused`]): typst's edit of 12 crates was refused in
    /// 72 ms of a 306 ms link, under a quarter of it alone, and as the
    /// fifth refusal in a row made the next 16 links rest, where the
    /// release before, refused in 103 ms, kept trying and re-placed 21
    /// of the next edits.
    ///
    /// An edit of several objects is remembered as a group, as only an
    /// edit that changes all of them again surely reaches as much: one of
    /// ruff's that changed 15 crates had 17 edits of one crate after it
    /// link in full (102 ms each, against patches of 14 to 30 ms).
    pub fn refused_for(mut self, took: Duration, reason: &str) {
        if waits() {
            return;
        }
        let late = if self.full.0 == 0 { 2 * COSTLY } else { (2 * COSTLY).min(self.full.duration() / 4) };
        let kept = self.full.duration() / 6;
        if reason.contains(REACHES) && took.saturating_add(kept) >= late {
            let edited = EDITED.with(|edited| edited.clone());
            self.outgrown.retain(|outgrown| !edited.contains(&outgrown.object));
            self.outgrown.extend(Outgrown::group(&edited));
            // (The oldest go first, past a few dozen.)
            let extra = self.outgrown.len().saturating_sub(GROUP);
            self.outgrown.drain(..extra);
            // It says nothing of the next link's edit, of another object:
            // three such in a row had the patches of two others, each half
            // the link's time, not tried.
            LINK.with(|link| {
                if let Some(link) = link.as_mut() {
                    link.1 = took;
                }
            });
            return self.write();
        }
        self.refused(took)
    }

    /// Whether this link's edit (`keys`, as the state names them) changes
    /// every object of a group whose edits are not tried, counting it.
    pub fn outgrew<'a>(mut self, keys: impl Iterator<Item = &'a str>) -> bool {
        let hash = |key: &str| {
            key.bytes().fold(0xcbf2_9ce4_8422_2325, |hash: u64, byte| {
                (hash ^ u64::from(byte)).wrapping_mul(0x0000_0100_0000_01b3)
            })
        };
        let edited: Vec<u64> = keys.map(hash).collect();
        let all = self.outgrown.clone();
        let waited = all.iter().find(|outgrown| outgrown.covered(&all, &edited)).is_some_and(|&found| {
            for outgrown in self.outgrown.iter_mut().filter(|outgrown| outgrown.group == found.group) {
                outgrown.left.tick();
            }
            true
        });
        EDITED.with(move |was| *was = edited);
        if waited {
            self.write();
        }
        waited
    }

    pub fn refused(self, took: Duration) {
        self.refused_as(took, false);
    }

    /// An attempt was refused after `took`, `foreseen` if for what its
    /// edit is ([`Attempt::foreseen`]).
    fn refused_as(mut self, took: Duration, foreseen: bool) {
        if waits() {
            return;
        }
        LINK.with(|link| {
            if let Some(link) = link.as_mut() {
                link.1 = took;
            }
        });
        // The link refused is made in full and keeps all a patch needs, for
        // nothing: about a sixth of it ([`Record::rests`]), which counts with
        // the attempt. firedancer-dev's re-places were refused in 2 ms, and
        // never counted, while each link kept 10 ms (and 33 ms of CPU) more
        // than one without the incremental layout: not one rested.
        let kept = self.full.duration() / 6;
        // A refusal for what the edit is predicts the next edit's: for a
        // link shorter than four times `QUICK`, a quarter of it is cost
        // enough. A Rust release edit of ripgrep on an M4 was refused in
        // 2.7 ms of a 13 ms link, and with the 2.2 ms the link kept fell
        // short of 5 ms: no link ever rested, and each lost 2.4 ms (14%)
        // to one without the incremental layout.
        let quarter = self.full.duration() / 4;
        let costly = if foreseen && self.full.0 != 0 { self.costly().min(quarter) } else { self.costly() };
        if took.saturating_add(kept) >= costly || eager() {
            // One that took twice what the link in full does is as good as
            // three: the next links are not kept waiting to learn it again.
            let worked = working(took);
            let twice = self.full.0 != 0 && worked >= 4 * COSTLY && worked.as_millis() > 2 * u128::from(self.full.0);
            // One refused for what its edit is is tried once more at once,
            // and refused so again, the links rest: a Rust release build's
            // every edit rewrites most of the crate's code, and waited 20
            // links to rest where the third could.
            if self.backoff.words().1 != 0 {
                self.budget = false;
            }
            self.backoff.reject(foreseen, twice);
            self.write();
        }
    }

    /// What a refusal takes to count: `COSTLY`, or a sixteenth of the link
    /// in full if that is less (but not under `QUICK`).
    fn costly(&self) -> Duration {
        match self.full.0 {
            0 => COSTLY,
            full => (Duration::from_millis(full.into()) / 16).clamp(QUICK, COSTLY),
        }
    }

    /// The size from which this link's edit is not tried, for a patch as
    /// large having lost: asked before the changed inputs are read, where
    /// their sizes alone say as much. None for every 32nd link, which is
    /// tried whatever its size: `large` then says the same of it.
    pub fn learned(mut self) -> Option<u64> {
        if self.lost.0 == 0 {
            return None;
        }
        let tried = self.stopped.tick();
        self.write();
        TRIED.with(move |was| *was = Some(tried));
        (!tried).then_some(u64::from(self.lost.0) << 10)
    }

    /// Whether an edit of `bytes` is as large as one whose patch lost:
    /// then it is not tried, but for every 32nd link.
    pub fn large(&mut self, bytes: usize) -> bool {
        EDIT.store(bytes, std::sync::atomic::Ordering::Relaxed);
        if self.lost.0 == 0 || bytes >> 10 < self.lost.0 as usize {
            return false;
        }
        // `learned` counted this link already, if it was asked.
        TRIED.with(|tried| *tried).map_or_else(
            || {
                let tried = self.stopped.tick();
                self.write();
                !tried
            },
            |tried| !tried,
        )
    }

    pub fn placed(mut self, took: Duration) {
        // (A patch made while waiting is no link in full either: what it
        // took is not the time the next patch is measured against.)
        LINK.with(|link| {
            if let Some(link) = link.as_mut() {
                link.2 = true;
            }
        });
        if waits() {
            return;
        }
        let size = EditKiB(u32::try_from(EDIT.load(std::sync::atomic::Ordering::Relaxed) >> 10).unwrap_or(u32::MAX));
        if self.full.0 != 0 && working(took) > self.full.duration() + COSTLY {
            // (An edit that was not measured has no size to remember.)
            self.lost = if self.lost.0 == 0 || size.0 == 0 { self.lost.max(size) } else { self.lost.min(size) };
            return self.refused(took.max(COSTLY));
        }
        // A template this patch laid out again is one to lay out again.
        let template = TEMPLATE.load(std::sync::atomic::Ordering::Relaxed) && self.template.word() != 0;
        // An object that is patched after all is tried the next time too.
        let edited = EDITED.with(|edited| edited.clone());
        let known = self.outgrown.len();
        self.outgrown.retain(|outgrown| !edited.contains(&outgrown.object));
        if self.backoff.words().0 != 0
            || self.lost.0 != 0 && size >= self.lost
            || template
            || known != self.outgrown.len()
        {
            self.backoff = RefusalBackoff::default();
            self.lost = if size >= self.lost { EditKiB(0) } else { self.lost };
            self.template = if template { RemainingEdits::default() } else { self.template };
            self.write();
        }
    }

    fn linked(mut self, took: Duration) {
        self.full = ElapsedMillis(u32::try_from(took.as_millis()).unwrap_or(u32::MAX).max(1));
        self.write();
    }
}

/// The refusals and links left of a link that is not to be laid out again
/// ([`Record::skips`]): it is still patched where the edit is quiet, which
/// costs a fraction of the link (an object grown, moved or newly used is
/// what a re-placing patch was refused for). Its outcome is not counted:
/// a quiet patch says nothing of the next re-placement.
static WAITING: Mutex<Option<RefusalBackoff>> = Mutex::new(None);

/// This link is one not to lay out again, after `refused` refusals, `left`
/// more links before the next attempt.
pub fn wait(backoff: RefusalBackoff) {
    WAITING.with(move |waiting| *waiting = Some(backoff));
}

fn waits() -> bool {
    WAITING.with(|waiting| waiting.is_some())
}

/// This link, one not to lay out again ([`wait`]) in an image no
/// re-placing patch laid out, takes no quiet edit either: its attempt only
/// looks for a rebuild that changed nothing.
pub fn wait_for_unchanged() {
    UNCHANGED.store(true, std::sync::atomic::Ordering::Relaxed);
}

/// Whether this process's link looks only for a rebuild that changed
/// nothing ([`wait_for_unchanged`]): any input whose bytes changed is
/// refused before it is read in full.
pub fn looks_for_unchanged() -> bool {
    UNCHANGED.load(std::sync::atomic::Ordering::Relaxed) && waits()
}

static UNCHANGED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Why this link is not laid out again, if it waits.
pub fn waiting() -> Result<(), String> {
    match WAITING.with(|waiting| *waiting) {
        Some(backoff) => {
            let (refused, left) = backoff.words();
            Err(format!("its last {refused} attempts were refused: {left} more links before the next"))
        }
        None => Ok(()),
    }
}

/// Whether this process's link rests ([`Record::rests`]), after
/// [`rested`] has counted it too.
pub fn resting() -> bool {
    RESTS.load(std::sync::atomic::Ordering::Relaxed)
}

static RESTS: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// What the last link in full of the output beside `cache` took, if any
/// is known (`bald_patch_ledger` weighs patches against it).
pub fn full_link(cache: Option<&Path>) -> Option<Duration> {
    Some(Record::of(cache).full).filter(|full| full.0 != 0).map(|full| full.duration())
}

/// When this process's link began to look for a patch, what the attempt
/// took before it was refused, and whether a patch was made instead.
static LINK: Mutex<Option<(Instant, Duration, bool)>> = Mutex::new(None);

/// Whether this process's link is one tried whatever its edit's size, once
/// `Record::learned` has said.
static TRIED: Mutex<Option<bool>> = Mutex::new(None);

/// Whether this process's link set out to lay a thread-local template out
/// again.
static TEMPLATE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// The objects this process's link found changed, each by a hash of its key.
static EDITED: Mutex<Vec<u64>> = Mutex::new(Vec::new());

/// The bytes of the objects this process's link found changed.
static EDIT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// Whether this process's link is one [`Record::rests`] said rests.
static RESTING: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Count this link, which no patch in place served, as one not tried, if
/// it rests.
pub fn rested(cache: Option<&Path>) {
    if RESTING.swap(false, std::sync::atomic::Ordering::Relaxed) {
        Record::of(cache).skips();
    }
}

#[cfg(test)]
fn rested_at(cache: &Path) {
    RESTING.store(false, std::sync::atomic::Ordering::Relaxed);
    Record::at(Some(cache)).skips();
}

/// A patch attempt of a format with no re-placing patch of its own (Mach-O,
/// MinGW PE), spaced and rested as ELF's are: a Rust release edit rewrites
/// most codegen units, and every Mach-O patch of one declines; every MinGW
/// edit with `--gc-sections` declines but for the narrow patch. Each such
/// link paid the attempt and the incremental image's room for nothing.
pub struct Attempt<'a> {
    cache: Option<&'a Path>,
    began: Instant,
}

/// The attempt at a patch of the output beside `cache`, or why this link
/// is one not to try ([`Record::skips`]).
pub fn attempt(cache: Option<&Path>) -> Result<Attempt<'_>, String> {
    let began = begin();
    match Record::of(cache).skips() {
        Some(backoff) => {
            let (refused, left) = backoff.words();
            Err(format!("its last {refused} attempts were refused: {left} more links before the next"))
        }
        None => Ok(Attempt { cache, began }),
    }
}

impl Attempt<'_> {
    /// The attempt patched the output, or was refused.
    pub fn ended(self, patched: bool) {
        let record = Record::of(self.cache);
        match patched {
            true => record.placed(self.began.elapsed()),
            false => record.refused(self.began.elapsed()),
        }
    }

    /// The attempt was refused for what the edit is, not for where its
    /// patch ran out: a Mach-O edit that replaces more of the image's code
    /// than a patch pays for, a MinGW `--gc-sections` edit that may change
    /// what is live. The build's next edit is likely the same: the next
    /// link is tried at once, and if it is refused too, the links rest.
    pub fn foreseen(self) {
        Record::of(self.cache).refused_as(self.began.elapsed(), true);
    }
}

/// A link that may be patched begins: it is measured from here.
pub fn begin() -> Instant {
    LINK.with(|link| {
        if link.is_none() {
            STALLED.with(|stalled| *stalled = bald_pressure_stall::stalled_total());
        }
        link.get_or_insert_with(|| (Instant::now(), Duration::ZERO, false)).0
    })
}

/// This link was not made in full: nothing had changed, or a patch in place
/// that no [`Attempt`] made served it. What it took is no measure for the
/// next patch.
pub fn stood_in() {
    LINK.with(|link| {
        if let Some(link) = link.as_mut() {
            link.2 = true;
        }
    });
}

/// The link is done. If it ran in full, what that took, less the attempt
/// at a patch before it, is noted beside `cache` for the next patch to be
/// measured against.
pub fn linked(cache: Option<&Path>) {
    if let Some((began, attempt, false)) = LINK.with(Option::take) {
        Record::of(cache).linked(began.elapsed().saturating_sub(attempt));
    }
}

/// The machine's stall total when this process's link began to look for
/// a patch ([`bald_pressure_stall::stalled_total`]).
static STALLED: Mutex<Option<Duration>> = Mutex::new(None);

/// `took`, less the time since the link began to look for a patch in which
/// the whole machine waited on I/O or memory: the patch, which had work,
/// made no progress then either. A patch that waited on a flushing disk
/// says nothing of what the next costs: on a host whose writeback had
/// fallen behind, one object's patch of Bald's own debug build stalled
/// for 1.7 s, was counted lost against a 1.2 s link, and no edit was
/// tried again for 31 links. (`some` pressure would count other programs'
/// waits too, and hide a patch that is slow.)
fn working(took: Duration) -> Duration {
    let since = STALLED
        .with(|stalled| *stalled)
        .zip(bald_pressure_stall::stalled_total())
        .map(|(began, now)| now.saturating_sub(began));
    took.saturating_sub(since.unwrap_or_default())
}

#[cfg(test)]
mod tests {
    use super::{COSTLY, Duration, Record};

    #[test]
    fn only_a_short_pause_for_a_quick_budget_refusal_checks_the_next_edit() {
        let dir = tempfile::tempdir().unwrap();
        let cache = dir.path().join("out.bald-cache");
        let of = || Record::at(Some(&cache));
        let short = Duration::from_millis(1);
        of().linked(Duration::from_millis(320));
        for _ in 0..3 {
            of().inspected(short, true, false);
        }
        for left in (0..4).rev() {
            assert!(of().checks_budget());
            assert_eq!(of().skips().unwrap().words(), (3, left));
            of().inspected(short, true, true);
            assert_eq!(of().backoff.words(), (3, left));
        }
        assert!(!of().checks_budget());
        of().inspected(short, true, false);
        assert!(of().checks_budget());
        of().skips().unwrap();
        of().inspected(COSTLY, true, true);
        assert!(!of().checks_budget());
        assert_eq!(of().backoff.words(), (4, 7));
        for _ in 0..7 {
            of().skips().unwrap();
        }
        of().inspected(short, true, false);
        assert_eq!(of().backoff.words(), (5, 16));
        assert!(!of().checks_budget());
        for (took, budget) in [(COSTLY, true), (short, false)] {
            of().served();
            for _ in 0..3 {
                of().inspected(took, budget, false);
            }
            assert_eq!(of().backoff.words(), (3, 4));
            assert!(!of().checks_budget());
        }
    }

    #[test]
    fn a_stall_never_makes_a_measured_time_longer() {
        // Wherever the kernel keeps them, the totals only grow: a stall
        // never makes a measured time longer.
        assert!(super::working(COSTLY) <= COSTLY);
    }

    #[test]
    fn a_template_not_laid_out_again_is_told_so_at_once_for_a_while() {
        let dir = tempfile::tempdir().unwrap();
        let cache = dir.path().join("out.bald-cache");
        let of = || Record::at(Some(&cache));
        assert!(!of().template_waits());
        of().template_tried();
        // What else the record counts keeps it, and a record without it reads.
        of().refused(COSTLY);
        assert_eq!((0..40).filter(|_| of().template_waits()).count(), 32);
        let side = bald_input_cache_io::side_file(&cache, ".elf-refused");
        let bytes = std::fs::read(&side).unwrap();
        assert_eq!(bytes.len(), 24);
        std::fs::write(&side, &bytes[..20]).unwrap();
        assert!(!of().template_waits() && of().backoff.words().0 == 1);
        // A patch that lays the template out again after all forgets it.
        of().template_tried();
        of().placed(COSTLY);
        assert!(!of().template_waits());
    }

    #[test]
    fn an_object_whose_edit_reached_too_much_is_not_tried_for_a_while() {
        let dir = tempfile::tempdir().unwrap();
        let cache = dir.path().join("out.bald-cache");
        let of = || Record::at(Some(&cache));
        let edit = |key: &'static str| of().outgrew(std::iter::once(key));
        // Not one refused soon, nor for another reason.
        assert!(!edit("wide.o"));
        of().refused_for(COSTLY, "what moves reaches 74 objects, more than 64");
        of().refused_for(4 * COSTLY, "an edited script-provided binding needs a full link");
        assert!(!edit("wide.o"));
        of().refused_for(4 * COSTLY, "what moves reaches 74 objects, more than 64");
        // Its next 32 edits are not tried; another object's are, however
        // many such refusals came in a row.
        (0..3).for_each(|_| of().refused_for(4 * COSTLY, "what moves reaches 74 objects, more than 64"));
        assert!(of().skips().is_none());
        assert!(!edit("other.o"));
        assert!(edit("wide.o"));
        of().refused_for(4 * COSTLY, "what moves reaches 74 objects, more than 64");
        assert_eq!((0..40).filter(|_| edit("wide.o")).count(), 32);
        // Refused again, it waits again, until a patch of it is made.
        of().refused_for(4 * COSTLY, "thread-local data that changes reaches 65 MiB of objects");
        assert!(edit("wide.o"));
        of().placed(COSTLY);
        assert!(!edit("wide.o"));
        assert_eq!(std::fs::read(bald_input_cache_io::side_file(&cache, ".elf-refused")).unwrap().len(), 24);
        // Of a link of 120 ms, one refused in 30 ms is soon enough to count.
        let quick: Vec<u8> = [0u32, 0, 120, 0, 0, 0].iter().flat_map(|word| word.to_le_bytes()).collect();
        std::fs::write(bald_input_cache_io::side_file(&cache, ".elf-refused"), quick).unwrap();
        assert!(!edit("wide.o"));
        of().refused_for(COSTLY * 3 / 5, "the edit reaches 62 MiB of objects (36 changed, 22 more)");
        assert!(!edit("other.o"));
        assert!(edit("wide.o"));
        // Of a link of 306 ms, one refused in 72 ms, with the sixth the
        // refused link keeps, cost a quarter: it is remembered, and counts
        // toward no rest.
        let typst: Vec<u8> = [4u32, 0, 306, 0, 0, 0].iter().flat_map(|word| word.to_le_bytes()).collect();
        std::fs::write(bald_input_cache_io::side_file(&cache, ".elf-refused"), typst).unwrap();
        assert!(!edit("crates.o"));
        of().refused_for(Duration::from_millis(72), "the edit reaches 99 MiB of objects");
        assert_eq!(of().backoff.words(), (4, 0));
        assert!(edit("crates.o"));
        // (Here, as the edit a link found is the process's.)
        several_objects_wait_only_whole(&dir.path().join("several.bald-cache"));
    }

    /// An edit of several objects that reached too much waits only whole.
    fn several_objects_wait_only_whole(cache: &std::path::Path) {
        let of = || Record::at(Some(cache));
        let edit = |keys: &[&str]| of().outgrew(keys.iter().copied());
        let reaches = || of().refused_for(4 * COSTLY, "the edit reaches 5 MiB of objects");
        assert!(!edit(&["crate.o", "dep.o"]));
        reaches();
        // An edit of one of them is tried; one of both, or more, is not.
        assert!(!edit(&["crate.o"]));
        assert!(!edit(&["dep.o", "other.o"]));
        assert!(edit(&["dep.o", "crate.o"]));
        assert!(edit(&["crate.o", "other.o", "dep.o"]));
        // Both count each such edit: 32 in all.
        assert_eq!((0..40).filter(|_| edit(&["crate.o", "dep.o"])).count(), 30);
        // An edit of more objects than a record keeps is not remembered.
        let many: Vec<String> = (0..=bald_elf_replace_counters::GROUP).map(|at| format!("{at}.o")).collect();
        let many: Vec<&str> = many.iter().map(String::as_str).collect();
        assert!(!edit(&many));
        reaches();
        assert!(!edit(&many) && !edit(&many[..1]));
        // A patch of one of them breaks the group.
        assert!(!edit(&["crate.o", "dep.o"]));
        reaches();
        assert!(!edit(&["crate.o"]));
        of().placed(COSTLY);
        assert!(!edit(&["crate.o", "dep.o"]));
        // An entry from a record without groups keeps nothing.
        let legacy = [0u32, 0, 0, 0, 0, 0, 7, 0, 32].map(u32::to_le_bytes).concat();
        std::fs::write(bald_input_cache_io::side_file(cache, ".elf-refused"), legacy).unwrap();
        assert!(of().outgrown.is_empty());
    }

    #[test]
    fn all_but_the_last_link_not_tried_rest() {
        let dir = tempfile::tempdir().unwrap();
        let cache = dir.path().join("out.bald-cache");
        let of = || Record::at(Some(&cache));
        assert!(of().rests().is_none());
        let link = || of().rests().inspect(|_| super::rested_at(&cache));
        // Of four links not to try, or eight, none rests.
        for skipped in [4, 8] {
            (0..if skipped == 4 { 3 } else { 1 }).for_each(|_| of().refused(COSTLY));
            assert!(of().rests().is_none());
            assert_eq!((0..9).filter(|_| of().skips().is_some()).count(), skipped);
        }
        // Of sixteen, fifteen rest, and the last keeps what a patch needs.
        of().refused(COSTLY);
        assert_eq!((0..17).filter_map(|_| link()).collect::<Vec<_>>(), (1..16).rev().collect::<Vec<_>>());
        // One that rests and is patched in place is not counted.
        assert_eq!(of().skips().map(|b| b.words()), Some((5, 0)));
        assert!(of().rests().is_none() && of().skips().is_none());
    }

    #[test]
    fn a_refusal_for_what_the_edit_is_is_tried_once_more_then_rests() {
        let dir = tempfile::tempdir().unwrap();
        let cache = dir.path().join("out.bald-cache");
        let of = || Record::at(Some(&cache));
        let foreseen = |took| of().refused_as(took, true);
        // A quick one counts no more than another refusal.
        foreseen(COSTLY / 2);
        assert!(of().skips().is_none());
        // The next link is tried at once...
        foreseen(COSTLY);
        assert!(of().skips().is_none() && of().rests().is_none());
        // ...and refused for another reason, it counts as a second refusal...
        of().refused(COSTLY);
        assert!(of().skips().is_none() && of().rests().is_none());
        // ...but refused twice for what the edit is, the next fifteen rest.
        foreseen(COSTLY);
        foreseen(COSTLY);
        assert_eq!(of().rests(), Some(15));
        // One that is patched in between starts over.
        of().placed(COSTLY);
        foreseen(COSTLY);
        of().placed(COSTLY);
        foreseen(COSTLY);
        assert!(of().skips().is_none());
        // After refusals of other kinds, it is spaced as they are.
        of().placed(COSTLY);
        (0..3).for_each(|_| of().refused(COSTLY));
        (0..4).for_each(|_| assert!(of().skips().is_some()));
        foreseen(COSTLY);
        assert!(of().skips().is_none());
        foreseen(COSTLY);
        assert_eq!(of().rests(), Some(15));
        // From there, back-off as before.
        (0..16).for_each(|_| assert!(of().skips().is_some()));
        foreseen(COSTLY);
        assert_eq!(of().rests(), Some(31));
    }

    #[test]
    fn a_refusal_for_what_the_edit_is_counts_against_a_quarter_of_a_short_link() {
        let dir = tempfile::tempdir().unwrap();
        let cache = dir.path().join("out.bald-cache");
        let of = || Record::at(Some(&cache));
        let foreseen = |took| of().refused_as(took, true);
        // Of a 13 ms link, which keeps 2.2 ms for nothing, a foreseen
        // refusal in 1.2 ms is a quarter: two in a row rest.
        of().linked(Duration::from_millis(13));
        foreseen(Duration::from_micros(1200));
        assert!(of().skips().is_none() && of().rests().is_none());
        foreseen(Duration::from_micros(1200));
        assert_eq!(of().rests(), Some(15));
        // Another refusal as quick does not count.
        let cache = dir.path().join("other.bald-cache");
        let of = || Record::at(Some(&cache));
        of().linked(Duration::from_millis(13));
        (0..4).for_each(|_| of().refused(Duration::from_micros(1200)));
        assert!(of().skips().is_none());
        // Nor does a foreseen one under a quarter.
        let cache = dir.path().join("third.bald-cache");
        let of = || Record::at(Some(&cache));
        of().linked(Duration::from_millis(13));
        (0..4).for_each(|_| of().refused_as(Duration::from_micros(900), true));
        assert!(of().skips().is_none() && of().rests().is_none());
    }

    #[test]
    fn links_no_patch_serves_are_spaced_and_one_that_is_starts_over() {
        let dir = tempfile::tempdir().unwrap();
        let cache = dir.path().join("out.bald-cache");
        let of = || Record::at(Some(&cache));
        // Three in a row, then four and eight that are counted off as they
        // come, each followed by one more that is not served.
        (0..3).for_each(|_| of().unserved());
        for skipped in [4, 8] {
            assert!(of().rests().is_none());
            (0..skipped).for_each(|_| of().unserved());
            assert!(of().skips().is_none());
            of().unserved();
        }
        // Then sixteen, which rest but for the last.
        assert_eq!(of().rests(), Some(15));
        // Served: the next are tried.
        of().served();
        assert!(of().rests().is_none() && of().skips().is_none());
    }

    #[test]
    fn refusals_count_against_a_short_link_in_full() {
        let dir = tempfile::tempdir().unwrap();
        let cache = dir.path().join("out.bald-cache");
        let of = || Record::at(Some(&cache));
        // A sixteenth of a 24 ms link is less than 5 ms, which is what such
        // a link cannot spare; the refused link keeps a sixth of it, 4 ms,
        // for nothing, so a refusal in 1 ms costs it that much.
        of().linked(Duration::from_millis(24));
        for _ in 0..3 {
            of().refused(Duration::from_micros(900));
        }
        assert!(of().skips().is_none());
        for _ in 0..3 {
            assert!(of().skips().is_none());
            of().refused(Duration::from_millis(1));
        }
        assert_eq!(of().skips().map(|b| b.words()), Some((3, 3)));
        // After a 120 ms link, what it keeps is cost enough: a refusal
        // however quick counts.
        let cache = dir.path().join("long.bald-cache");
        let of = || Record::at(Some(&cache));
        of().linked(Duration::from_millis(120));
        for _ in 0..3 {
            assert!(of().skips().is_none());
            of().refused(Duration::from_micros(1));
        }
        assert_eq!(of().skips().map(|b| b.words()), Some((3, 3)));
    }

    #[test]
    fn refusals_in_a_row_space_the_attempts_out() {
        let dir = tempfile::tempdir().unwrap();
        let cache = dir.path().join("out.bald-cache");
        let of = || Record::at(Some(&cache));
        // Quick refusals never count; three costly ones skip four links.
        of().refused(COSTLY / 2);
        assert!(of().skips().is_none());
        for _ in 0..3 {
            assert!(of().skips().is_none());
            of().refused(COSTLY);
        }
        assert_eq!(
            (0..5).map(|_| of().skips().map(|b| b.words())).collect::<Vec<_>>(),
            [Some((3, 3)), Some((3, 2)), Some((3, 1)), Some((3, 0)), None]
        );
        // Refused again: twice as many each time, and no more than 64.
        for skipped in [8, 16, 32, 64, 64] {
            of().refused(COSTLY);
            assert_eq!((0..80).filter(|_| of().skips().is_some()).count(), skipped);
        }
        // A patch starts over.
        of().placed(COSTLY);
        of().refused(COSTLY);
        assert!(of().skips().is_none());
        // One slower than the link in full is no better than a refusal.
        of().linked(COSTLY * 2);
        // (By 50 ms or more: less is no loss to count, and starts over.)
        of().placed(COSTLY * 3);
        for _ in 0..3 {
            assert!(of().skips().is_none());
            of().placed(COSTLY * 4 - COSTLY / 2);
        }
        assert_eq!(of().skips().map(|b| b.words()), Some((3, 3)));
        of().placed(COSTLY);
        assert!(of().skips().is_none());
        // One attempt at more than twice the link's time is enough.
        of().refused(COSTLY * 5);
        assert_eq!(of().skips().map(|b| b.words()), Some((3, 3)));
        of().placed(COSTLY);
        of().placed(COSTLY * 5);
        assert_eq!(of().skips().map(|b| b.words()), Some((3, 3)));
        of().placed(COSTLY);
        // An edit as large as one whose patch lost is not tried, but for
        // every 32nd; a smaller one is, and a large one that wins forgets.
        assert!(!of().large(8 << 20));
        of().placed(COSTLY * 5);
        assert!(!of().large(4 << 20));
        of().placed(COSTLY);
        let stopped = |bytes: usize| (0..64).filter(|_| of().large(bytes)).count();
        assert_eq!((stopped(8 << 20), stopped(9 << 20), stopped((8 << 20) - 1024)), (62, 62, 0));
        assert_eq!((0..32).map(|_| of().large(16 << 20)).collect::<Vec<_>>(), [vec![true; 31], vec![false]].concat());
        of().placed(COSTLY);
        assert_eq!(stopped(8 << 20), 0);
        // Asked before the inputs are read, the size stands for 31 links
        // of 32, and `large` says of each what was said then.
        of().placed(COSTLY * 5);
        assert_eq!(of().learned(), Some(8 << 20));
        assert!(of().large(8 << 20) && !of().large(7 << 20));
        assert_eq!((0..31).filter_map(|_| of().learned()).count(), 30);
        assert!(!of().large(8 << 20));
    }

    #[test]
    fn invalid_cached_counters_cannot_delay_retries() {
        let dir = tempfile::tempdir().unwrap();
        let cache = dir.path().join("cache");
        let side = bald_input_cache_io::side_file(&cache, ".elf-refused");
        for bad in [33, u32::MAX] {
            let words = [3, bad, 100, 1, bad, bad, 1, 0, bad];
            std::fs::write(&side, words.map(u32::to_le_bytes).concat()).unwrap();
            let mut record = Record::at(Some(&cache));
            assert!(record.skips().is_none());
            assert!(record.outgrown.first().is_none_or(|outgrown| outgrown.left.word() == 0));
            assert!(!record.stopped.tick());
            assert_eq!(record.stopped.word(), 1);
            assert!(!record.template_waits());
        }
    }
}
