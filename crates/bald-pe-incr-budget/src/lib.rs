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

/// Decline a patch whose new objects (rustc's repartitioned codegen units),
/// which have no old slots to reuse, need more of an output section's tail
/// reserve than is left: placing them would fail only after the patch had
/// replayed their users (ruff's 170 units overflowed `.rdata` after five
/// rounds, 1.2 s). A lower bound: a copy of an ANY COMDAT may go to another
/// object's.
pub fn new_objects_fit(
    state: &bald_pe_incr_state::state::State<'_>,
    objects: &[(usize, bald_coff::CoffObject<'_>)],
) -> Result<(), Decline> {
    use bald_coff_types::{IMAGE_COMDAT_SELECT_ANY, IMAGE_SCN_LNK_INFO, IMAGE_SCN_LNK_REMOVE};
    use bald_pe_comdat::Comdat;
    let mut needs = vec![0u64; state.outputs.len()];
    for (_, object) in objects.iter().filter(|(oi, _)| state.objects[*oi].is_unrecorded()) {
        let Ok(roles) = bald_pe_comdat::comdat_info(object) else { continue };
        let leader_counts = |si: usize| match roles[si] {
            Some(Comdat::Leader { selection, .. }) => selection != IMAGE_COMDAT_SELECT_ANY,
            None | Some(Comdat::Unique) => true,
            _ => false,
        };
        for (si, header) in object.sections.iter().enumerate() {
            let name = object.section_name_at(si);
            let counts = match roles[si] {
                Some(Comdat::Associative { .. }) => {
                    bald_pe_comdat::association_owner(&roles, si).is_some_and(leader_counts)
                }
                _ => leader_counts(si),
            };
            if !counts
                || header.characteristics & (IMAGE_SCN_LNK_REMOVE | IMAGE_SCN_LNK_INFO) != 0
                || name.starts_with(b".debug")
                || header.size_of_raw_data == 0
            {
                continue;
            }
            let Some(out) = bald_pe_incr_model::output_named(&state.outputs, &state.merges, name) else { continue };
            let align = bald_coff_types::align_of_characteristics(header.characteristics).max(1);
            let at = needs[out as usize].next_multiple_of(align);
            needs[out as usize] = at + u64::from(header.size_of_raw_data);
        }
    }
    for (output, &need) in state.outputs.iter().zip(&needs) {
        let left = output.reserve.1.saturating_sub(output.cursor);
        if need > left {
            return Err(Decline::reserve_full(
                &output.name,
                format!(
                    "the reserve of {} is full: new objects need {need:#x} bytes of it, {left:#x} are left",
                    String::from_utf8_lossy(&output.name)
                ),
            ));
        }
    }
    Ok(())
}
