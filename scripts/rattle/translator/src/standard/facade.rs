//! Compare direct standard calls before and after using the Rust facade
//! of a helper. In both configurations check the new import set, lints,
//! and fully qualified compiler MIR. This never certifies the helper itself.
use crate::{graph::Package, import_cleanup::Inventory, resolve::Resolver};
use anyhow::{Result, ensure};
use serde_json::Value;
use std::{
    collections::BTreeSet,
    path::{Path, PathBuf},
};

pub(crate) struct Before {
    mir: [String; 2],
    imports: Inventory,
}

impl Before {
    pub fn capture(files: BTreeSet<PathBuf>, id: &str, p: &Package, src: &Path, r: &Resolver<'_>) -> Result<Self> {
        let mir = [r.qualified_mir(id, p, src, false)?, r.qualified_mir(id, p, src, true)?];
        let imports = Inventory::capture(files, id, p, src, r)?;
        Ok(Self { mir, imports })
    }

    pub fn compare(
        self,
        operation: &str,
        id: &str,
        p: &Package,
        src: &Path,
        r: &Resolver<'_>,
    ) -> Result<(Vec<Value>, Vec<String>)> {
        let removed = self.imports.clean(id, p, src, r)?;
        let mut hashes = vec![];
        for (test, before) in [false, true].into_iter().zip(self.mir) {
            r.check_lints(id, p, src, test)?;
            let after = r.qualified_mir(id, p, src, test)?;
            ensure!(!before.is_empty() && before == after, "{operation} changed qualified MIR in test={test}");
            hashes.push(r.mir_digest(id, p, src, test, &after)?);
        }
        Ok((removed, hashes))
    }
}
