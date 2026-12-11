//! A single changed input after a validated, unchanged-command sweep.
use bald_fast_relink_plan::input::Candidate;
use bald_fast_relink_plan::{CacheUpdatePlan, ForeignChanges, ForeignVerdict};
use bald_input_cache_format::Loaded;
use bald_input_cache_state::CacheRead;

/// Admission may rerun replacement inspection against this sweep's observed file identity.
pub struct ReplaceRetry<'a> {
    generation: &'a [u8; 16],
    inspect: Box<dyn FnOnce() -> ForeignVerdict + 'a>,
}

impl<'a> ReplaceRetry<'a> {
    pub(super) fn new<'link: 'a>(
        cache: CacheRead<'link>,
        loaded: &'link Loaded<'link>,
        candidate: &Candidate<'_, 'a>,
        file_count: usize,
        warnings: Vec<&'a str>,
        output_restored: bool,
    ) -> Self {
        let (check, kind, observed) = (candidate.check.clone(), candidate.kind, candidate.observed);
        let inspect = move || {
            let one = Candidate { check: &check, kind, observed };
            let reads = super::replace_reads(cache);
            let inspected = bald_par::temp_root(|par| {
                super::inspect::inspect(par, loaded, &[one], file_count, false, reads, &super::foreign_input)
            });
            // Serial inspection may re-stat a candidate. Its handle still has
            // to belong to the generation admitted by the original sweep.
            let path = std::path::Path::new(check.disk_path.as_ref());
            if bald_input_cache_io::stat_path(path).map(|(_, id)| id) != observed {
                return ForeignVerdict::Full(bald_fast_relink_plan::FastRelinkMiss::InputProofFailed);
            }
            match inspected {
                Err(reason) => ForeignVerdict::Full(reason),
                Ok(done) => {
                    let plan = CacheUpdatePlan {
                        repairs: done.repairs,
                        output_restored,
                        warnings: warnings.into_iter().map(str::to_owned).collect(),
                        ..Default::default()
                    };
                    if done.patch_files.is_empty() {
                        ForeignVerdict::Null(plan)
                    } else {
                        ForeignVerdict::Changed(ForeignChanges::new(plan, done.patch_files))
                    }
                }
            }
        };
        Self { generation: &loaded.generation, inspect: Box::new(inspect) }
    }

    /// Consume the proof only in the invocation that validated the manifest and output.
    pub fn inspect(self, cache: CacheRead<'_>) -> Option<ForeignVerdict> {
        std::ptr::eq(self.generation, &cache.loaded()?.generation).then(self.inspect)
    }
}
