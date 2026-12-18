#![forbid(unsafe_code)]

use bald_coff::CoffObject;
use bald_coff_types::{IMAGE_SCN_ALIGN_MASK, IMAGE_SCN_MEM_EXECUTE, IMAGE_SCN_MEM_WRITE, IMAGE_SCN_TYPE_NO_PAD};
use bald_icf_partition::partition;
use bald_parallel_write::runs;
use bald_pe_comdat::Comdat;
use bald_pe_icf_types::{Candidates, Node};
use bald_pe_write_types::InputSectionRef;
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
use rustc_hash::FxHasher;
use std::hash::{Hash, Hasher};
mod retained;
include!("build.rs");

/// Code, unwind metadata and vtables fold regardless of address significance in ICF All.
pub fn ignores_significance(object: &CoffObject<'_>, si: usize, role: &Option<Comdat<'_>>) -> bool {
    object.sections[si].characteristics & IMAGE_SCN_MEM_EXECUTE != 0
        || matches!(object.section_name_at(si), b".pdata" | b".xdata")
        || matches!(role, Some(Comdat::Leader { key, .. }) if key.starts_with(b"??_7") || key.starts_with(b"_ZTV"))
}

#[cfg(kani)]
mod proofs;
