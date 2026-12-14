//! Consume an issued capability against the original loaded instance, a
//! byte-identical copy, or no cache. Model the OS stat after re-inspection.
use crate::{
    FastRelinkMiss, ForeignChanges, ForeignVerdict, MetadataIdentity, NullUpdatePlan, bald_par, foreign_input,
};

struct Loaded {
    generation: [u8; 16],
    inspection: Option<bool>,
}
#[derive(Clone, Copy)]
struct CacheRead<'a>(Option<&'a Loaded>);
impl<'a> CacheRead<'a> {
    fn loaded(self) -> Option<&'a Loaded> {
        self.0
    }
}
#[derive(Clone)]
struct Check<'a> {
    disk_path: &'a Snapshot,
}
struct Snapshot(Option<MetadataIdentity>);
impl Snapshot {
    fn new(s: &Self) -> &Self {
        s
    }
}
impl AsRef<Snapshot> for Snapshot {
    fn as_ref(&self) -> &Snapshot {
        self
    }
}
struct Candidate<'a, 'link> {
    check: &'a Check<'link>,
    kind: (),
    observed: Option<MetadataIdentity>,
}
mod bald_input_cache_io {
    pub(super) fn stat_path(path: &super::Snapshot) -> Option<((), crate::MetadataIdentity)> {
        path.0.map(|id| ((), id))
    }
}
fn replace_reads(cache: CacheRead<'_>) -> &Loaded {
    cache.loaded().unwrap()
}
mod inspect {
    use super::{Candidate, FastRelinkMiss, Loaded, bald_par};
    pub(super) struct Done {
        pub repairs: (),
        pub patch_files: Vec<()>,
    }
    pub(super) fn inspect(
        par: &bald_par::Par,
        loaded: &Loaded,
        candidates: &[Candidate<'_, '_>],
        count: usize,
        renamed: bool,
        reads: &Loaded,
        build: &dyn Fn(&bald_par::Par, (), (), u64, ()) -> Result<(), FastRelinkMiss>,
    ) -> Result<Done, FastRelinkMiss> {
        assert!(std::ptr::eq(loaded, reads));
        assert!(count == 3 && candidates.len() == 1 && !renamed);
        let changed = loaded.inspection.ok_or(FastRelinkMiss::PatchProofFailed)?;
        let patch_files = if changed { vec![build(par, (), (), 23, ())?] } else { vec![] };
        Ok(Done { repairs: (), patch_files })
    }
}

mod retry {
    use super::{CacheRead, Candidate, ForeignChanges, ForeignVerdict, NullUpdatePlan, bald_input_cache_io, bald_par};
    use crate as bald_fast_relink_plan;
    type Loaded<'a> = super::Loaded;
    mod std {
        pub(super) use ::std::ptr;
        pub(super) mod path {
            pub(crate) type Path = super::super::super::Snapshot;
        }
    }
    include!("retry.rs");
}

#[kani::proof]
#[kani::unwind(4)]
fn generation_bound_retry() {
    let inspection: Option<bool> = kani::any();
    let original = Loaded { generation: kani::any(), inspection };
    let copy = Loaded { generation: original.generation, inspection };
    let observed: MetadataIdentity = kani::any();
    let path = Snapshot(kani::any());
    let check = Check { disk_path: &path };
    let candidate = Candidate { check: &check, kind: (), observed: Some(observed) };
    let cache = CacheRead(Some(&original));
    let restored: bool = kani::any();
    let retry = retry::ReplaceRetry::new(cache, &original, &candidate, 3, vec![], restored);
    let current: u8 = kani::any();
    let binding = match current {
        0 => None,
        1 => Some(&original),
        _ => Some(&copy),
    };
    let result = retry.inspect(&bald_par::Par, CacheRead(binding));
    assert!(result.is_some() == (current == 1));
    if let Some(verdict) = result {
        if path.0 != Some(observed) {
            assert!(matches!(verdict, ForeignVerdict::Full(FastRelinkMiss::InputProofFailed)));
        } else {
            match (verdict, inspection) {
                (ForeignVerdict::Full(FastRelinkMiss::PatchProofFailed), None) => {}
                (ForeignVerdict::Null(plan), Some(false)) => {
                    assert!(plan.restored == restored && !plan.rename);
                }
                (ForeignVerdict::Changed(ForeignChanges(plan, files)), Some(true)) => {
                    assert!(plan.restored == restored && !plan.rename);
                    assert!(files.len() == 1);
                }
                _ => unreachable!(),
            }
        }
    }
}
