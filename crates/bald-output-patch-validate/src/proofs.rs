//! A fixture for the Kani proofs of crates which apply a checked plan.
use crate::ValidatedPatchOperation;
use bald_input_cache_patch::{PatchMode, PatchPlan};

/// One data field at most. Keep the production admission, range and byte checks.
pub fn data_fields(plan: &PatchPlan, limit: usize) -> anyhow::Result<Vec<ValidatedPatchOperation<'_>>> {
    assert!(plan.files.len() == 1 && plan.metadata.is_none() && plan.build_id.is_none());
    assert!(plan.repairs.is_empty() && plan.originals.is_empty() && plan.code_rewrites.is_empty());
    super::check_pending(plan)?;
    Ok(match plan.files[0].secs.as_slice() {
        [] => vec![],
        [sec] => {
            let mode = &sec.output.as_ref().unwrap().mode;
            let PatchMode::FieldWrites { writes } = mode else { panic!("expected field") };
            let [write] = writes.as_slice() else { panic!("expected one field") };
            vec![ValidatedPatchOperation::FieldWrite(super::field_repair(write, limit)?)]
        }
        _ => panic!("unexpected sections"),
    })
}
