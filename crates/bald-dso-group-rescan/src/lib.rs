#![forbid(clippy::pub_use)]
// GNU repeats a group only after an input introduced a strong undefined.
use bald_dso_selection_policy::order::InputOrder;
use bald_dynamic::SharedObject;
use bald_input_types::FileRef;
use bald_resolve_types::{Definition, PositionalHistory, Resolution, StrongReference};

pub fn required(
    files: &[FileRef<'_>],
    dsos: &[SharedObject<'_>],
    resolution: &Resolution<'_>,
    order: InputOrder<'_>,
    rank: u32,
) -> bool {
    if resolution.positional_history.iter().any(|event| {
        matches!(event,
        PositionalHistory::Demand { file, .. } if files[file.index()].origin.rank() == rank)
    }) {
        return true;
    }
    resolution.globals.iter().any(|global| {
        let Some(StrongReference::File(file)) = global.strong_reference() else {
            return false;
        };
        if files[file.index()].origin.rank() != rank {
            return false;
        }
        let position = order.ranks.files.0[file.index()];
        match global.def {
            Definition::Section(origin) => order.ranks.files.0[origin.file.index()] > position,
            Definition::Dynamic { source, .. } => {
                source.dso().is_none_or(|id| dsos[id.index()].as_needed || order.ranks.dsos.0[id.index()] > position)
            }
            Definition::WeakUndef | Definition::DeferredUndef => true,
            Definition::Common { .. }
            | Definition::DiscardedCommon { .. }
            | Definition::Absolute { .. }
            | Definition::LinkerDefined => false,
        }
    })
}
