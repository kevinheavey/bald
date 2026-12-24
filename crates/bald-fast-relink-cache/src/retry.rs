//! A single changed input after a validated, unchanged-command sweep.
use bald_fast_relink_plan::input::{Candidate, CandidateKind, FileCheck};
use bald_fast_relink_plan::{ChangedInput, FastRelinkMiss, ForeignChanges, ForeignVerdict, NullUpdatePlan};
use bald_input_cache_format::Loaded;
use bald_input_cache_state::CacheRead;

/// Admission may rerun replacement inspection against this sweep's observed file identity.
pub struct ReplaceRetry<'link, 'a> {
    pub(super) cache: CacheRead<'link>,
    pub(super) loaded: &'link Loaded<'link>,
    pub(super) check: FileCheck<'a>,
    pub(super) kind: CandidateKind,
    pub(super) observed: Option<bald_input_name::MetadataIdentity>,
    pub(super) file_count: usize,
    pub(super) warnings: Vec<&'a str>,
    pub(super) output_restored: bool,
}

impl ReplaceRetry<'_, '_> {
    /// Consume the proof only in the invocation that validated the manifest and output.
    pub fn inspect(self, par: &bald_par::Par, cache: CacheRead<'_>) -> Option<ForeignVerdict> {
        if belongs(self.loaded, cache) { Some(self.verdict(par)) } else { None }
    }

    fn verdict(self, par: &bald_par::Par) -> ForeignVerdict {
        let one = Candidate { check: &self.check, kind: self.kind, observed: self.observed };
        let reads = super::replace_reads(self.cache);
        let inspected = super::inspect::inspect(
            par,
            self.loaded,
            &[one],
            self.file_count,
            false,
            reads,
            &super::inspect::new_bytes(),
        );
        // Serial inspection may re-stat a candidate. Its handle still has
        // to belong to the generation admitted by the original sweep.
        if !observed_still(&self.check, self.observed) {
            return ForeignVerdict::Full(FastRelinkMiss::InputProofFailed);
        }
        match inspected {
            Err(reason) => ForeignVerdict::Full(reason),
            Ok(done) => verdict(
                NullUpdatePlan::new(
                    done.repairs,
                    None,
                    self.output_restored,
                    self.warnings.iter().map(|&text| text.to_owned()).collect(),
                ),
                done.patch_files,
            ),
        }
    }
}

/// What the changed `files` of a proof ask for.
pub(super) fn verdict(plan: NullUpdatePlan, files: Vec<ChangedInput>) -> ForeignVerdict {
    if files.is_empty() {
        ForeignVerdict::Null(plan)
    } else {
        ForeignVerdict::Changed(ForeignChanges::new(plan.into_update(), files))
    }
}

/// Whether `cache` is the one that `loaded` was taken from.
fn belongs(loaded: &Loaded<'_>, cache: CacheRead<'_>) -> bool {
    cache.loaded().is_some_and(|now| std::ptr::eq(&loaded.generation, &now.generation))
}

fn observed_still(check: &FileCheck<'_>, observed: Option<bald_input_name::MetadataIdentity>) -> bool {
    bald_input_cache_io::stat_path(std::path::Path::new(check.disk_path.as_ref())).map(|(_, id)| id) == observed
}
