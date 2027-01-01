//! Under a .rs root Rattle aliases core to std throughout that crate.
//! Re-export just the stock operations a hand-proved allocation transfer
//! needs. The dependency contains no function bodies, axioms or shims.
use crate::reports::digest_bytes;
use anyhow::{Result, ensure};
use serde_json::json;
use std::path::Path;

pub const NAME: &str = "rt_byte_operations";
pub const MANIFEST: &str = "byte-operations.json";
const SOURCE: &str = "pub use core::operations::{addr, with_addr, heap_overflow};\n\
                      pub use core::slice::copy_to_raw;\n";

pub(in crate::byte_machine) fn publish(root: &Path, stage: &Path) -> Result<String> {
    let manifest = stage.join(MANIFEST);
    ensure!(!manifest.try_exists()? && !manifest.is_symlink(), "conflicting byte operations manifest");
    let label = crate::support::publish_files(root, NAME, &[("src/lib.rt", SOURCE)])?;
    crate::save_json(&manifest, &json!({"library":label, "reexports_sha256":digest_bytes(SOURCE.as_bytes())}))?;
    Ok(label)
}
