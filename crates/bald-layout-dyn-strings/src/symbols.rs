//! Which version each dynamic symbol has.
use bald_dynamic::SharedObject;
use bald_elf_types::{VER_NDX_GLOBAL, VER_NDX_LOCAL};
use bald_input_types::{DsoId, GlobalId};
use bald_layout_dyn_select::EffectiveDynamic;
use bald_resolve_types::Resolution;
use bald_version_script::ExportNodes;
use rayon::prelude::*;
use rustc_hash::FxHashMap;

use crate::base::dynamic_metadata;
use crate::needs::Version;
use crate::own::node_number;
use crate::versions::Definitions;

impl Definitions {
    /// The version an export is defined under, given the export-to-node map
    /// these definitions were built from.
    pub(crate) fn version(&self, export_node: &ExportNodes, global: GlobalId) -> u16 {
        match self.explicit_versions.get(&global) {
            Some(&number) => number,
            None => node_number(&self.node_versions, export_node.get(global.index())),
        }
    }
}

pub(crate) struct Symbols<'a, 'link> {
    pub(crate) lld: bool,
    pub(crate) dsos: &'a [SharedObject<'link>],
    pub(crate) resolution: &'a Resolution<'link>,
    pub(crate) effective: &'a FxHashMap<GlobalId, EffectiveDynamic>,
    pub(crate) definitions: &'a Definitions,
    /// From which `definitions` were built.
    pub(crate) nodes: &'a ExportNodes,
}

impl<'link> Symbols<'_, 'link> {
    pub(crate) fn versions(&self, par: &bald_par::Par, dynsyms: &[GlobalId]) -> Vec<Result<Version<&'link [u8]>, u16>> {
        par.iter(dynsyms).map(|&global| self.version(global)).collect()
    }

    /// The version of the symbol in the library that provides it, or its own number.
    fn version(&self, global: GlobalId) -> Result<Version<&'link [u8]>, u16> {
        let Some(metadata) = dynamic_metadata(global, self.resolution, self.effective) else {
            return Err(self.definitions.version(self.nodes, global));
        };
        // Only a definition has one of the file's own versions. A program can export a weak thread-local symbol that
        // nothing defines, for a library loaded later, and the loader would look for `x@V1` in that library.
        let Some(dso) = metadata.source.dso() else {
            return Err(if self.lld { VER_NDX_LOCAL } else { VER_NDX_GLOBAL });
        };
        self.library_version(dso, global).map(|version| (dso, version)).ok_or(VER_NDX_GLOBAL)
    }

    /// GNU ld records no version of a library that only another library needs.
    fn library_version(&self, dso: DsoId, global: GlobalId) -> Option<&'link [u8]> {
        let library = &self.dsos[dso.index()];
        if !self.lld && (library.indirect || library.copied_dependency) {
            return None;
        }
        library.definition(self.resolution.globals[global.index()].name())?.version
    }
}
