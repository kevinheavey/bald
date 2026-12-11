use crate::{FastRelinkMiss, FastVerdict};

/// Only the replacement path checks the image digest after timestamp drift.
pub enum PatchPermission {
    ReplaceOnly,
    InPlaceAllowed(InPlacePermit),
}

pub struct InPlacePermit(());

impl FastVerdict {
    pub fn pe_patch_permission(&self, authenticated_churn: bool) -> Option<PatchPermission> {
        let Self::Full(miss) = self else { return None };
        if *miss == FastRelinkMiss::OutputTimesChanged {
            return Some(PatchPermission::ReplaceOnly);
        }
        let allowed = matches!(
            miss,
            FastRelinkMiss::PatchProofFailed
                | FastRelinkMiss::CommandChanged
                | FastRelinkMiss::InspectionBytePolicy { .. }
                | FastRelinkMiss::InspectionFilePolicy { .. }
        ) || (*miss == FastRelinkMiss::ManifestRejected && authenticated_churn);
        allowed.then_some(PatchPermission::InPlaceAllowed(InPlacePermit(())))
    }
}

#[test]
fn timestamp_drift_never_authorizes_in_place() {
    for churn in [false, true] {
        assert!(matches!(
            FastVerdict::Full(FastRelinkMiss::OutputTimesChanged).pe_patch_permission(churn),
            Some(PatchPermission::ReplaceOnly)
        ));
        assert!(FastVerdict::Full(FastRelinkMiss::OutputChanged).pe_patch_permission(churn).is_none());
        assert_eq!(FastVerdict::Full(FastRelinkMiss::ManifestRejected).pe_patch_permission(churn).is_some(), churn);
    }
}
