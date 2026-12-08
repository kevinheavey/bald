//! Fold default-version aliases only after their providers have been selected.
use super::Aliases;
use bald_dynamic::SharedObject;
use bald_global_record::{Definition, StrongReference, table::GlobalTable};
use bald_input_name::NameHashKeys;
use bald_input_types::{FileRef, GlobalId};
use bald_resolve_types::{NameIndex, intern_alias};
use rustc_hash::FxHashSet;

#[derive(Default)]
pub struct Pending(pub(super) Vec<(GlobalId, GlobalId)>);
pub struct BoundInputs<'a, 'link> {
    pub globals: &'a mut GlobalTable<'link>,
    pub file_globals: &'a mut [&'link mut [GlobalId]],
    pub files: &'a [FileRef<'link>],
    pub dsos: &'a [SharedObject<'link>],
    pub shards: &'a mut NameIndex<'link>,
    pub name_hash_keys: &'a NameHashKeys,
    pub tls_candidates: &'a mut Vec<GlobalId>,
    pub dynamic_references: &'a mut Vec<GlobalId>,
}
impl Pending {
    pub fn apply(self, inputs: BoundInputs<'_, '_>) {
        if self.0.is_empty() {
            return;
        }
        let BoundInputs {
            globals,
            file_globals,
            files,
            dsos,
            shards,
            name_hash_keys,
            tls_candidates,
            dynamic_references,
        } = inputs;
        let mut aliases = Aliases::default();
        for (source, target) in self.0 {
            let (Definition::Dynamic { source: versioned, .. }, Definition::Dynamic { source: plain, .. }) =
                (globals.at(source.index()).def(), globals.at(target.index()).def())
            else {
                continue;
            };
            let Some(dso) = versioned.dso().filter(|_| plain.dso().is_some()) else { continue };
            let plain_dso = plain.dso().unwrap();
            if plain_dso != dso && (dsos[plain_dso.index()].as_needed || dsos[dso.index()].as_needed) {
                // Conditional providers still need their original per-name
                // arrival facts; do not redirect demand into a dropped DSO.
                continue;
            }
            let dso = &dsos[dso.index()];
            let (Some(plain), Some(versioned)) =
                (dso.definition(globals.at(target.index()).name()), dso.definition(globals.at(source.index()).name()))
            else {
                continue;
            };
            if plain.version.is_none() || !std::ptr::eq(*plain, *versioned) {
                continue;
            }
            if let Some(reference) = globals.at(source.index()).strong_ref() {
                let first = globals.at(target.index()).strong_ref();
                let merged = match (first, reference) {
                    (Some(StrongReference::File(a)), StrongReference::File(b)) => Some(StrongReference::File(a.min(b))),
                    (_, StrongReference::File(_)) | (None, _) => Some(reference),
                    (present, _) => present,
                };
                globals.at_mut(target.index()).set_strong_ref(merged);
                if let Definition::Dynamic { source, sym_type, size, .. } = globals.at(target.index()).def() {
                    globals.at_mut(target.index()).set_def(Definition::Dynamic { source, sym_type, size, weak: false });
                }
            }
            globals.at_mut(source.index()).set_strong_ref(None);
            aliases.insert(source, target, globals, files);
            globals.at_mut(source.index()).set_version_alias(true);
            intern_alias(shards, name_hash_keys, globals.at(source.index()).name(), target);
        }
        if aliases.targets.is_empty() {
            return;
        }
        let mut seen = FxHashSet::default();
        dynamic_references.retain_mut(|id| {
            if let Some(&target) = aliases.targets.get(id) {
                *id = aliases.identity_target(globals, target);
            }
            seen.insert(*id)
        });
        aliases.apply(globals, file_globals, tls_candidates, files);
    }
}
