use anyhow::{Context, Result};
use bald_error::implementation::integer_context_message as int_context_message;
use rustc_hash::FxHashMap;

use bald_input_types::GlobalId;
use bald_layout_dyn_select::EffectiveDynamic;
use bald_layout_types::DynStringOffset;
use bald_resolve_types::{Definition, DynamicSource, Resolution};

/// Prove a dynamic-string subphase's final table length once. Callers then
/// construct compact offsets without repeating this branch for every append.
pub fn validate_dynstr_growth(current: usize, lengths: impl IntoIterator<Item = usize>, phase: &str) -> Result<()> {
    let final_size = grown(current, lengths).with_context(|| format!("{phase} string table overflows usize"))?;
    u32::try_from(final_size).map_err(|conversion_error| {
        int_context_message(conversion_error, format!("{phase} string table exceeds 4 GiB"))
    })?;
    Ok(())
}

/// The size of a table of `current` bytes after appending texts of these
/// lengths, each with its NUL.
fn grown(current: usize, lengths: impl IntoIterator<Item = usize>) -> Option<usize> {
    let mut total = current;
    for length in lengths {
        total = total.checked_add(length)?.checked_add(1)?;
    }
    Some(total)
}

/// Append each text in order. The offsets are those of [`append_string`].
pub(crate) fn append_each(table: &mut Vec<u8>, texts: &[String]) -> Vec<DynStringOffset> {
    let mut offsets = Vec::with_capacity(texts.len());
    for text in texts {
        offsets.push(append_string(table, text.as_bytes()));
    }
    offsets
}

pub(crate) fn append_string(table: &mut Vec<u8>, text: &[u8]) -> DynStringOffset {
    let offset = DynStringOffset::from_usize_unchecked(table.len());
    table.extend_from_slice(text);
    table.push(0);
    offset
}

pub fn dynamic_metadata(
    global_index: GlobalId,
    resolution: &Resolution,
    effective: &FxHashMap<GlobalId, EffectiveDynamic>,
) -> Option<EffectiveDynamic> {
    effective.get(&global_index).copied().or_else(|| {
        let global = &resolution.globals[global_index.index()];
        match global.def {
            Definition::Dynamic { source, sym_type, size, .. } => Some(EffectiveDynamic { source, sym_type, size }),
            Definition::WeakUndef | Definition::DeferredUndef => Some(EffectiveDynamic {
                source: DynamicSource::UNRESOLVED,
                sym_type: global.unresolved_type(),
                size: 0,
            }),
            Definition::Section(_)
            | Definition::Common { .. }
            | Definition::LinkerDefined
            | Definition::Absolute { .. }
            | Definition::DiscardedCommon { .. } => None,
        }
    })
}
