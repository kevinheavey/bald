pub mod aliases;
pub mod private;
use bald_pe_incr_image::image::Image;
use bald_pe_incr_model::Resolved;
use bald_pe_incr_roots::Action;
use bald_pe_incr_state::state::State;
use bald_pe_incr_tables::headers::Headers;
use std::collections::BTreeSet;

/// Keep ownership updates even when a public thunk preserves the numeric value.
#[inline(always)]
pub fn define(state: &mut State, key: u128, value: Resolved, changed: &mut Vec<u128>) {
    if state.roots.as_ref().is_some_and(|roots| roots.value_cell(key)) && state.resolve_key(key) != Some(value) {
        changed.push(key);
    }
    state.add(key, value);
}

/// `define` of each of `values` in turn.
pub fn define_all(state: &mut State, values: Vec<(u128, Resolved)>, changed: &mut Vec<u128>) {
    for (key, value) in values {
        define(state, key, value, changed);
        // A COMDAT this patch kept as ANY (`State::patch_comdats`) stays
        // marked so, for the patches after it.
        if state.patch_comdats.get(&key) == Some(&bald_coff_types::IMAGE_COMDAT_SELECT_ANY)
            && let Some(binding) = state.added.get(key).copied()
        {
            state.added.insert(binding.with_any_comdat());
        }
    }
}

#[derive(Debug, PartialEq)]
enum RootUse {
    Required,
    Entry,
    Export(u32),
    Pointer(u32),
}

fn root_use(action: Action) -> Option<RootUse> {
    match action {
        Action::Selection
        | Action::Described
        | Action::Conditional
        | Action::Unknown
        | Action::Alias(_)
        | Action::PrivateSection { .. }
        | Action::BoundarySource { .. }
        | Action::SectionBoundary { .. }
        | Action::Topology { .. }
        | Action::TopologyOutput { .. } => None,
        Action::Required => Some(RootUse::Required),
        Action::Entry => Some(RootUse::Entry),
        Action::Export(slot) => Some(RootUse::Export(slot)),
        Action::Pointer(slot) => Some(RootUse::Pointer(slot)),
    }
}

pub fn apply(
    state: &State,
    headers: &Headers,
    image: &mut Image<'_>,
    changed: impl Iterator<Item = u128>,
) -> Result<(), String> {
    let Some(roots) = &state.roots else {
        return Ok(());
    };
    let changed: BTreeSet<_> = changed.collect();
    for key in changed {
        for root in roots.for_key(key) {
            let Some(action) = root_use(root.action) else { continue };
            let resolved = state.resolve_key(key).ok_or("a required external root lost its provider")?;
            let relative = |image_base: u64| match resolved {
                Resolved::Defined { rva, .. } | Resolved::Address(rva) => Ok(rva),
                Resolved::Absolute(value) => Ok(value.wrapping_sub(image_base) & u64::from(u32::MAX)),
                Resolved::Gone => Err("an external root has no value"),
            };
            let field = |rva, size| -> Result<usize, String> {
                let start = headers.file_offset(rva).ok_or("root field is unmapped")?;
                let last = headers
                    .file_offset(rva.checked_add(size - 1).ok_or("root field overflows")?)
                    .ok_or("root field is unbacked")?;
                if last != start + size - 1 {
                    return Err("root field crosses backing extents".into());
                }
                usize::try_from(start).map_err(|_| "root file offset exceeds usize".into())
            };
            let write_rva = |image: &mut Image<'_>, at, value| -> Result<(), String> {
                let value = u32::try_from(value).map_err(|_| "root RVA exceeds PE limits")?;
                if image.read(at, 4).as_deref() != Some(value.to_le_bytes().as_slice()) {
                    image.write(at, &value.to_le_bytes())?;
                }
                Ok(())
            };
            match action {
                RootUse::Required => continue,
                RootUse::Entry => {
                    if matches!(resolved, Resolved::Absolute(_)) {
                        return Err("entry point became absolute".into());
                    }
                    write_rva(image, headers.optional + 16, relative(state.image_base)?)?;
                }
                // A table a patch writes has cells of its own
                // (`bald_pe_incr_export_patch`).
                RootUse::Export(_) if state.exports.as_deref().is_some_and(|e| e.changed || e.cells.is_some()) => {}
                RootUse::Export(slot) => {
                    let value = relative(state.image_base)?;
                    write_rva(image, field(u64::from(slot), 4)?, value)?;
                }
                RootUse::Pointer(slot) => {
                    let value = match resolved {
                        Resolved::Defined { rva, .. } | Resolved::Address(rva) => {
                            state.image_base.checked_add(rva).ok_or("local import pointer overflows")?
                        }
                        Resolved::Absolute(value) => value,
                        Resolved::Gone => return Err("an external root has no value".into()),
                    };
                    if headers.pe32 {
                        let value = u32::try_from(value).map_err(|_| "local import pointer exceeds PE32 limits")?;
                        image.write(field(u64::from(slot), 4)?, &value.to_le_bytes())?;
                    } else {
                        image.write(field(u64::from(slot), 8)?, &value.to_le_bytes())?;
                    }
                }
            }
        }
    }
    Ok(())
}

#[test]
fn policy_roots_skip_lookup_and_required_preserves_provider_checks() {
    assert_eq!(root_use(Action::Conditional), None);
    assert_eq!(root_use(Action::Alias(12)), None);
    assert_eq!(root_use(Action::Required), Some(RootUse::Required));
    assert_eq!(root_use(Action::Entry), Some(RootUse::Entry));
    assert_eq!(root_use(Action::Export(5)), Some(RootUse::Export(5)));
    assert_eq!(root_use(Action::Pointer(5)), Some(RootUse::Pointer(5)));
}
