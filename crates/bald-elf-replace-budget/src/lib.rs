//! The budgets a patch is held to: no more objects or bytes than it lays
//! out sooner than a full link writes the image.

use bald_fast_relink_plan::{ChangedInput, ForeignChanges};
use bald_input_cache_format::Loaded;

/// Whether `rustc` drove the link the cache records: its objects cost a
/// patch more for their size than a C compiler's, and a full link less.
pub fn rustc(loaded: &Loaded<'_>) -> bool {
    let direct = loaded.index.keys().filter(|key| !key.contains(&b'(')).filter_map(|key| std::str::from_utf8(key).ok());
    direct.into_iter().any(|path| matches!(bald_input_name::stable_input_name(path), std::borrow::Cow::Owned(_)))
}
/// Most edits fit both budgets. Identifying a Rust build scans every
/// direct input and is needed only when the applicable limit matters.
fn exceeded<T: Ord + Copy>(amount: T, native: T, rust: T, is_rust: impl FnOnce() -> bool) -> Option<T> {
    if amount <= native.min(rust) {
        return None;
    }
    let limit = if native != rust && is_rust() { rust } else { native };
    (amount > limit).then_some(limit)
}
/// Fail if `objects` are more than a patch of an image of `size` bytes
/// lays out sooner than a link writes it (`replace_sooner_objects`).
pub fn fewer(objects: usize, size: usize, loaded: &Loaded<'_>) -> Result<(), String> {
    let budget = |rust| bald_performance_policy::fast_relink::PRODUCTION.replace_sooner_objects(size as u64, rust);
    match exceeded(objects, budget(false), budget(true), || rustc(loaded)) {
        Some(most) => {
            Err(format!("the edit changes {objects} objects, more than {most}, which a full link places sooner"))
        }
        None => Ok(()),
    }
}
/// The bytes of the loose objects an edit rebuilt.
pub fn loose(changes: &ForeignChanges) -> usize {
    let loose = |file: &&ChangedInput| !file.data.starts_with(b"!<arch>\n");
    changes.files.iter().filter(loose).map(|file| file.data.len()).sum()
}
/// An edit that rebuilds more than a patch places sooner than a link is told
/// so before anything of the image or its cache is read: that took a fifth
/// of a second of such an edit's full link.
pub fn sooner(bytes: usize, size: usize, rustc: impl FnOnce() -> bool) -> Result<(), String> {
    let budget = |rust| bald_performance_policy::fast_relink::PRODUCTION.replace_sooner_bytes(size as u64, rust);
    match exceeded(bytes as u64, budget(false), budget(true), rustc) {
        Some(_) => Err(format!(
            "the edit changes {} MiB of objects in an image of {} MiB, which a full link places sooner",
            bytes >> 20,
            size >> 20
        )),
        None => Ok(()),
    }
}

#[cfg(kani)]
#[kani::proof]
fn lazy_budget_keeps_the_same_limit_and_skips_irrelevant_driver_scans() {
    let (amount, native, rust, is_rust): (u64, u64, u64, bool) = kani::any();
    let mut scanned = false;
    let found = exceeded(amount, native, rust, || {
        scanned = true;
        is_rust
    });
    let limit = if is_rust { rust } else { native };
    assert!(found == (amount > limit).then_some(limit));
    assert!(!scanned || native != rust && (amount > native || amount > rust));
}
