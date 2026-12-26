//! Patch attempts weighed on balance against links in full.
use std::path::{Path, PathBuf};
use std::time::Duration;

/// Less lost than this, in milliseconds, pauses nothing. A link of 3 ms loses
/// more than itself whenever a patch waits for a processor, and the bytes of
/// a patched output are not those of a link in full: the outputs of short
/// links would vary from run to run for no time won.
const NOTICED: i32 = 50;

/// What a Mach-O output's patch attempts have won or lost on balance,
/// against its last link in full (`bald_elf_replace_spaced::full_link`): a patch made wins what it
/// took less than that link, and an attempt that ends in a link in full
/// loses what it took (finding what changed, the proofs, the state read).
/// Refusals in a row space attempts out (`bald_elf_replace_spaced`); this pauses them
/// where they lose on balance though they are not refused in a row:
/// typst's re-placing patches won 10 to 60 ms each, every other one, and
/// the refusals between them lost 100, as every link not patched lost 30
/// to finding so. Once the balance has lost a link in full, and at least
/// [`NOTICED`], the next 4 links make no attempt, then 8, and so on to 64, each pause followed by
/// one link that does; a patch that wins on balance starts over.
pub struct Ledger {
    path: Option<PathBuf>,
    full: Duration,
    /// Milliseconds won (positive) or lost on balance.
    balance: i32,
    /// The links still to make no attempt, and the pauses in a row.
    pause: u32,
    paused: u32,
}

impl Ledger {
    /// The ledger beside `cache`. It weighs times, which a link may
    /// follow only where attempts are spaced by them: not where a test or
    /// fuzzer spaces every refusal (`eager`) or none (`0`).
    pub fn of(cache: Option<&Path>) -> Self {
        let spaced = bald_env::replace_spacing() == bald_env::ReplaceSpacing::Spaced;
        let cache = cache.filter(|_| spaced);
        Self::at(cache, bald_elf_replace_spaced::full_link(cache).unwrap_or_default())
    }

    fn at(cache: Option<&Path>, full: Duration) -> Self {
        let path = cache.map(|cache| bald_input_cache_io::side_file(cache, ".patch-ledger"));
        let bytes = path
            .as_deref()
            .and_then(|path| bald_input_cache_io::read_regular(path).ok())
            .filter(|bytes| bytes.len() == 12);
        let word = |at: usize| {
            bytes.as_deref().and_then(|bytes| bytes.get(at..at + 4)?.try_into().ok()).map_or(0, u32::from_le_bytes)
        };
        // No legitimate pause is longer than the longest.
        let (pause, paused) = (word(4), word(8));
        let valid = pause <= 64;
        Self {
            path,
            full,
            balance: if valid { word(0).cast_signed() } else { 0 },
            pause: if valid { pause } else { 0 },
            paused: if valid { paused.min(8) } else { 0 },
        }
    }

    fn write(&self) {
        if let Some(path) = &self.path {
            let words = [self.balance.cast_unsigned(), self.pause, self.paused];
            let _ = bald_input_cache_io::write_regular(path, &words.map(u32::to_le_bytes).concat());
        }
    }

    /// Why this link makes no attempt, counting it.
    pub fn skips(mut self) -> Option<String> {
        self.pause = self.pause.checked_sub(1)?;
        self.write();
        Some(format!("patches lost more than they won: {} more links before the next attempt", self.pause))
    }

    /// An attempt that took `took` ended, `patched` or in a link in full.
    pub fn settle(mut self, took: Duration, patched: bool) {
        let full = self.full.as_millis().min(1 << 20) as i32;
        // Before a link in full is known there is nothing to weigh.
        if full == 0 {
            return;
        }
        let took = took.as_millis().min(1 << 20) as i32;
        let change = if patched { full - took } else { -took };
        // A long past weighs no more than a few links' worth.
        self.balance = (self.balance + change).clamp(-4 * full, 4 * full);
        if patched && self.balance >= 0 {
            self.paused = 0;
        }
        if self.balance < -full.max(NOTICED) {
            self.pause = 4 << self.paused.min(4);
            self.paused = (self.paused + 1).min(8);
            self.balance = 0;
        }
        self.write();
    }
}

#[cfg(test)]
mod tests {
    use super::Ledger;
    use std::time::Duration;

    #[test]
    fn short_links_do_not_pause_for_noise() {
        let dir = tempfile::tempdir().unwrap();
        let cache = dir.path().join("out.bald-cache");
        let ledger = |full| Ledger::at(Some(&cache), Duration::from_millis(full));
        for _ in 0..20 {
            ledger(3).settle(Duration::from_millis(500), true);
            assert!(ledger(3).skips().is_none());
        }
        // A link of 20 ms that keeps losing does.
        (0..3).for_each(|_| ledger(20).settle(Duration::from_millis(20), false));
        assert!(ledger(20).skips().is_some());
    }

    #[test]
    fn attempts_that_lose_on_balance_pause() {
        let dir = tempfile::tempdir().unwrap();
        let cache = dir.path().join("out.bald-cache");
        let full = std::cell::Cell::new(Duration::ZERO);
        let ledger = || Ledger::at(Some(&cache), full.get());
        // Nothing is weighed before a link in full is known.
        ledger().settle(Duration::from_millis(500), false);
        assert!(ledger().skips().is_none());
        full.set(Duration::from_millis(200));
        // Patches that win 20 ms, every other link, against refusals of 100.
        for _ in 0..2 {
            ledger().settle(Duration::from_millis(180), true);
            assert!(ledger().skips().is_none());
            ledger().settle(Duration::from_millis(100), false);
            assert!(ledger().skips().is_none());
        }
        ledger().settle(Duration::from_millis(180), true);
        ledger().settle(Duration::from_millis(100), false);
        // 3 x 20 won, 3 x 100 lost: more than the 200 ms link. Four pause.
        let skipped: Vec<_> = (0..5).map(|_| ledger().skips()).collect();
        assert!(skipped[..4].iter().all(Option::is_some) && skipped[4].is_none());
        // Losing again pauses eight; a patch that wins on balance starts over.
        for _ in 0..3 {
            ledger().settle(Duration::from_millis(100), false);
        }
        assert_eq!((0..10).filter(|_| ledger().skips().is_some()).count(), 8);
        ledger().settle(Duration::from_millis(20), true);
        for _ in 0..3 {
            ledger().settle(Duration::from_millis(100), false);
        }
        assert_eq!((0..10).filter(|_| ledger().skips().is_some()).count(), 0);
        ledger().settle(Duration::from_millis(100), false);
        assert_eq!((0..10).filter(|_| ledger().skips().is_some()).count(), 4);
    }
}
