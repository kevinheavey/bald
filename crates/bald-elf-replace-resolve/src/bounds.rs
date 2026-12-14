//! A discontiguous re-placement cannot extend the original data/BSS bounds.
use bald_elf_replace_image::Image;
use bald_elf_replace_object::Object;
use bald_elf_replace_plan::{Old, Plan};
use bald_elf_types::{SHF_ALLOC, SHF_TLS, SHF_WRITE, SHT_NOBITS};

pub(super) fn data_bound(name: &[u8]) -> bool {
    bald_elf_replace_plan::DATA_BOUNDS.contains(&name)
}

include!("bounds/placement.rs");

#[cfg(kani)]
mod proofs {
    include!("../tests/kani/placement.rs");
}
