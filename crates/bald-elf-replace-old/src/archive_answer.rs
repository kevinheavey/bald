//! Reuse an archive-selection answer across rounds of one patch.
use rustc_hash::FxHashSet;
use std::hash::{Hash as _, Hasher as _};

/// The last question and answer; the loaded generation separates links.
static ANSWERED: bald_par::Mutex<Option<(u64, Result<(), String>)>> = bald_par::Mutex::new(None);

/// Equal generations, risky names and edited keys must ask the same archive proof.
/// Debug builds recheck a hit. The proof runs outside the lock (it may work
/// on every core): callers asking at once may each prove the same answer.
pub fn check<'a>(
    generation: [u8; 16],
    risky: &FxHashSet<u64>,
    edited: impl Iterator<Item = &'a str>,
    check: impl Fn() -> Result<(), String>,
) -> Result<(), String> {
    let asked = {
        let (mut names, mut keys): (Vec<u64>, Vec<&str>) = (risky.iter().copied().collect(), edited.collect());
        names.sort_unstable();
        keys.sort_unstable();
        let mut hasher = rustc_hash::FxHasher::default();
        (generation, names, keys).hash(&mut hasher);
        hasher.finish()
    };
    let answered =
        ANSWERED.with(|answers| answers.as_ref().filter(|(question, _)| *question == asked).map(|(_, a)| a.clone()));
    let answer = match answered {
        Some(answer) => {
            debug_assert_eq!(answer, check());
            answer
        }
        None => check(),
    };
    let stored = answer.clone();
    ANSWERED.with(move |answers| *answers = Some((asked, stored)));
    answer
}
