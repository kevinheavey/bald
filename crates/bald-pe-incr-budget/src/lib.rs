//! How many inputs a PE patch may take on, replayed ones included, before
//! a full link is predicted faster (`bald_pe_incr_files::Costs`).
use bald_relink_reason::{Decline, Kind};

/// Only the priced batch can reach the replay loader.
#[repr(transparent)]
pub struct BudgetedReplay<T>(Vec<T>);

impl<T> BudgetedReplay<T> {
    pub fn inputs(self) -> impl Iterator<Item = T> {
        self.0.into_iter()
    }
}

/// Decline a patch that replays `inputs` inputs, changed and unchanged,
/// where the output's learned costs predict a full link faster. A changed
/// initializer table replays every contributor to it: on O3DE 750 objects,
/// whose patch took ten times the full link. Not where links are compared
/// (`BALD_INTERNAL_REPLACE_SPACING=0`).
pub fn replay<T>(
    cache: bald_input_cache_state::CacheRead<'_>,
    expanded: usize,
    batch: Vec<T>,
) -> Result<BudgetedReplay<T>, Decline> {
    let inputs = expanded + batch.len();
    if bald_env::replace_spacing() == bald_env::ReplaceSpacing::Off
        || !bald_pe_incr_files::Costs::read(cache).patch_loses(inputs)
    {
        return Ok(BudgetedReplay(batch));
    }
    Err(Decline::new(
        Kind::Performance,
        format!("a full link is predicted faster than a patch replaying {inputs} inputs"),
    ))
}

/// Decline a patch of `objects` changed objects where the output's learned
/// costs, per object laid out (`bald_pe_incr_files::note_patch`), predict a
/// full link faster.
pub fn objects(cache: bald_input_cache_state::CacheRead<'_>, objects: usize) -> Result<(), Decline> {
    if bald_env::replace_spacing() == bald_env::ReplaceSpacing::Off
        || !bald_pe_incr_files::Costs::read(cache).patch_loses(objects)
    {
        return Ok(());
    }
    Err(Decline::new(Kind::Performance, format!("a full link is predicted faster than a patch of {objects} objects")))
}
