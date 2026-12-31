//! The alias in alias.rs is used by rustc when checking consumers. This
//! package is what Rattle actually uses. Include contracts, proofs and
//! their original license in the content-addressed dependency.
use super::{NAME, REFERENCE};
use crate::{reports::digest_bytes, slice_start};
use anyhow::Result;
use serde_json::{Value, json};
use std::{collections::BTreeMap, path::Path};

pub(super) fn publish(root: &Path) -> Result<(String, Value)> {
    let start_proof = slice_start::proof(NAME);
    let files = [
        ("src/lib.rt", include_str!("lib.rt")),
        ("src/access.rt", include_str!("access.rt")),
        ("src/pointers.rt", include_str!("pointers.rt")),
        ("src/mut_start.rt", include_str!("mut_start.rt")),
        ("src/__rattle_slice_start.rt", slice_start::SOURCE),
        ("specs/Lib.antt", include_str!("specs/Lib.antt")),
        ("proofs/Lib.antt", include_str!("proofs/Lib.antt")),
        ("proofs/Access.antt", include_str!("proofs/Access.antt")),
        ("proofs/MutStart.antt", include_str!("proofs/MutStart.antt")),
        ("proofs/Pointers.antt", include_str!("proofs/Pointers.antt")),
        ("proofs/SliceStart.antt", &start_proof),
        ("LICENSE", slice_start::LICENSE),
    ];
    let label = crate::support::publish_files(root, NAME, &files)?;
    let digests: BTreeMap<_, _> = files.iter().map(|(name, body)| (*name, digest_bytes(body.as_bytes()))).collect();
    let info = json!({"library":label,"files_sha256":digests,"reference_sha256":digest_bytes(REFERENCE.as_bytes())});
    Ok((label, info))
}
