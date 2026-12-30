//! rustc's codegen units that came and went (`ForeignChanges::churn`): loose
//! objects a patch removes, and new ones it adds after the recorded objects.

use crate::Changed;
use bald_binary_read::{pod, read_u32_le, slice};
use bald_fast_relink_plan::ForeignChanges;
use bald_macho_incr_state::{GlobalState, StateView};
use bald_macho_patch_snapshot::FileRecord;
use bald_macho_patch_snapshot::loading::Loading;
use bald_macho_types::{
    LC_SEGMENT_64, MachHeader64, S_INIT_FUNC_OFFSETS, S_MOD_INIT_FUNC_POINTERS, S_MOD_TERM_FUNC_POINTERS,
};

/// The recorded objects of the units that are gone, and the units that are
/// new, indexed past the state's objects in command-line order.
pub(crate) fn units<'snapshot>(
    state: &StateView<'_>,
    changes: &ForeignChanges,
    index_of: &dyn Fn(&str) -> Option<usize>,
    file_of: &dyn Fn(&str) -> Option<&'snapshot FileRecord>,
) -> Result<(Vec<usize>, Vec<Changed>), String> {
    let Some(churn) = &changes.churn else {
        return Ok((Vec::new(), Vec::new()));
    };
    // A unit added or removed moves the others in link order, and with them
    // the order archive members load in: which of several weak copies wins
    // could follow it.
    if (0..state.global_count())
        .any(|index| state.global_at(index).flags & GlobalState::WEAK != 0 && state.weak_copy_counts(index).0 > 1)
    {
        return Err("a weak name has several copies, whose winner codegen units moving could change".into());
    }
    let mut removed = Vec::with_capacity(churn.removed.len());
    for path in &churn.removed {
        let file = file_of(path)
            .filter(|file| !file.archive)
            .ok_or_else(|| format!("{path}, a codegen unit that is gone, was not recorded"))?;
        if file.members.first().is_none_or(|member| member.loading.autolink) {
            return Err("a codegen unit that is gone had autolink commands".into());
        }
        removed.push(index_of(path).ok_or_else(|| format!("{path}, a codegen unit that is gone, was not linked"))?);
    }
    let mut added = Vec::with_capacity(churn.added.len());
    // In command-line order, as a full link reads them.
    for path in churn.direct.iter().filter(|path| churn.added.contains(path)) {
        let input =
            (changes.files.iter()).find(|input| input.path == *path).ok_or("an added codegen unit was not read")?;
        let data: &'static [u8] = input.data;
        let loading = Loading::of(data).ok_or("an added codegen unit's load commands cannot be read")?;
        if loading.autolink {
            return Err("an added codegen unit has autolink commands".into());
        }
        // A patch places a new initializer after the others, where a full
        // link runs it in command-line order.
        if startup_order(data).is_none_or(|ordered| ordered) {
            return Err("an added codegen unit has initializers or terminators".into());
        }
        let index = state.object_count() + added.len();
        added.push(Changed { index, name: path.clone(), data });
    }
    Ok((removed, added))
}

/// Whether an object has a section of initializers or terminators, whose
/// order is the link's command-line order.
fn startup_order(data: &[u8]) -> Option<bool> {
    let header: MachHeader64 = pod(data, 0)?;
    for (_, command, bytes) in bald_macho_read::command_iter(data, &header).ok()? {
        if command.cmd != LC_SEGMENT_64 {
            continue;
        }
        let count = read_u32_le(bytes, 64)? as usize;
        let sections = slice(bytes, 72, count.checked_mul(80)?)?;
        for section in sections.as_chunks::<80>().0 {
            let kind = read_u32_le(section, 64)? & bald_macho_types::SECTION_TYPE;
            if matches!(kind, S_MOD_INIT_FUNC_POINTERS | S_MOD_TERM_FUNC_POINTERS | S_INIT_FUNC_OFFSETS) {
                return Some(true);
            }
        }
    }
    Some(false)
}
