use bald_dso_selection_policy::order::InputOrder;
mod metadata;
pub mod selection;
use anyhow::Result;
use bald_input_types::{DsoId, FileRef, GlobalId};
use bald_resolve_types::Resolution;
use rustc_hash::{FxHashMap, FxHashSet};
#[derive(Default, Clone, Copy)]
#[repr(transparent)]
pub struct RefFlags(pub u16);
impl RefFlags {
    pub const WEAK_CODE_ZERO: u16 = 256;
    pub const PLT_ADDRESS: u16 = 512;
    pub const DIRECT: u16 = 1;
    pub const GOT: u16 = 2;
    pub const TLS: u16 = 4;
    pub const PLT_CALL: u16 = 8;
    pub const ABS_REF: u16 = 16;
    pub const SIZE: u16 = 32;
    pub const TEXT_WORD: u16 = 64;
    pub const NOTEXT_DIRECT: u16 = 128;
    pub fn set(&mut self, bit: u16) {
        self.0 |= bit;
    }
    pub fn direct(self) -> bool {
        self.0 & Self::DIRECT != 0
    }
    pub fn got(self) -> bool {
        self.0 & Self::GOT != 0
    }
    pub fn tls(self) -> bool {
        self.0 & Self::TLS != 0
    }
    pub fn plt_call(self) -> bool {
        self.0 & Self::PLT_CALL != 0
    }
    pub fn abs_ref(self) -> bool {
        self.0 & Self::ABS_REF != 0
    }
    pub fn size(self) -> bool {
        self.0 & Self::SIZE != 0
    }
    pub fn size_only(self) -> bool {
        self.0 == Self::SIZE
    }
    /// A table of flags built with atomic bit updates.
    pub fn from_atomic(flags: Vec<std::sync::atomic::AtomicU16>) -> Vec<Self> {
        flags.into_iter().map(|flag| Self(flag.into_inner())).collect()
    }
}
pub enum ImportFlags {
    Sparse(FxHashMap<GlobalId, RefFlags>),
    Dense(Vec<RefFlags>),
}
impl Default for ImportFlags {
    fn default() -> Self {
        Self::Sparse(FxHashMap::default())
    }
}
impl ImportFlags {
    pub fn before_demotion(candidates: &[GlobalId], resolution: &Resolution<'_>) -> Self {
        // A forced root with no corresponding input symbol has no relocation
        // to diagnose. Preserve the real (including weak) object references.
        let mut flags: FxHashMap<_, _> = candidates
            .iter()
            .map(|&id| {
                let forced = resolution.globals[id.index()].strong_reference()
                    == Some(bald_resolve_types::StrongReference::Forced);
                (id, RefFlags(if forced { 0 } else { RefFlags::DIRECT }))
            })
            .collect();
        if flags.values().any(|flags| !flags.direct()) {
            for file in &resolution.file_globals {
                for id in file.iter() {
                    if let Some(flags) = flags.get_mut(id) {
                        flags.set(RefFlags::DIRECT);
                    }
                }
            }
        }
        Self::Sparse(flags)
    }
    /// Sparse forced roots can be present with no reference bits set.
    /// Only the dense representation uses zero as the absence sentinel.
    #[inline]
    pub fn get(&self, global: &GlobalId) -> Option<&RefFlags> {
        match self {
            Self::Sparse(flags) => flags.get(global),
            Self::Dense(flags) => flags.get(global.index()).filter(|flags| flags.0 != 0),
        }
    }
    pub fn contains_key(&self, global: &GlobalId) -> bool {
        self.get(global).is_some()
    }
}
impl std::ops::Index<&GlobalId> for ImportFlags {
    type Output = RefFlags;
    fn index(&self, global: &GlobalId) -> &RefFlags {
        self.get(global).unwrap_or_else(|| panic!("global {} is not imported", global.index()))
    }
}
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct EffectiveDynamic {
    pub source: bald_resolve_types::DynamicSource,
    pub sym_type: u8,
    pub size: u64,
}
const _: [(); 16] = [(); std::mem::size_of::<EffectiveDynamic>()];
pub struct DynamicSelection {
    pub archive_order: Option<Vec<DsoId>>,
    pub used_dsos: FxHashSet<DsoId>,
    pub dso_identities: Vec<DsoId>,
    pub retained_dsos: Vec<DsoId>,
    pub participating_naked: Vec<GlobalId>,
    pub effective_dynamic: FxHashMap<GlobalId, EffectiveDynamic>,
}
pub struct NeededSelection {
    pub used_dsos: FxHashSet<DsoId>,
    dso_identities: Vec<DsoId>,
    archive_order: Option<Vec<DsoId>>,
    /// For GNU ld, the libraries in the order in which they loaded, if a
    /// later pass over a group loaded one behind a library that follows it.
    loaded: Option<Vec<DsoId>>,
}
#[derive(Clone, Copy)]
pub struct UnresolvedPolicy {
    pub shared: bool,
    pub no_undefined: bool,
    pub unresolved: bald_args_elf::Unresolved,
    pub undef_action: bald_args_elf::UndefAction,
    pub allow_shlib_undefined: bool,
}
#[derive(Clone, Copy)]
pub struct SelectionOptions<'a> {
    pub script_facts: Option<&'a [bald_script_early::Defined]>,
    pub undefined_glob: &'a [String],
    /// The names `-u` asks for (see `bald_dso_selection_policy::requested`).
    pub undefined: &'a [bald_script_name::Name],
    pub gc_sections: bool,
    pub order: InputOrder<'a>,
    pub unresolved: UnresolvedPolicy,
    pub lld: bool,
    /// Where GNU ld's unresolved-reference reports go; standard error without.
    pub diagnostics: Option<&'a bald_args_diagnostics::Diagnostics>,
}
#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub fn select_dynamic_inputs<'link>(
    par: &bald_par::Par,
    files: &[FileRef<'link>],
    dsos: &[bald_dynamic::SharedObject<'link>],
    resolution: &Resolution<'link>,
    options: SelectionOptions<'_>,
    import_flags: &ImportFlags,
    import_order: &[GlobalId],
    naked_dynamic_imports: &[GlobalId],
) -> Result<DynamicSelection> {
    let NeededSelection { used_dsos, dso_identities, archive_order, loaded } = selection::select_needed(
        par,
        files,
        dsos,
        resolution,
        options,
        import_flags,
        import_order,
        naked_dynamic_imports,
    )?;
    let mut loader_scope = bald_layout_dyn_loader::loader_scope(
        par,
        dsos,
        resolution,
        options.unresolved.shared || options.lld,
        naked_dynamic_imports,
        &used_dsos,
        &dso_identities,
    );
    if !options.lld && options.unresolved.shared {
        bald_layout_dyn_loader::retain_referenced_roots(
            dsos,
            resolution,
            &dso_identities,
            &loader_scope.retained_dsos,
            &mut loader_scope.participating_naked,
        );
    }
    if let Some(order) = &archive_order {
        let mut ranks = vec![usize::MAX; dsos.len()];
        for (rank, id) in order.iter().enumerate() {
            ranks[id.index()] = rank;
        }
        loader_scope.retained_dsos.sort_by_key(|id| ranks[id.index()]);
    }
    let effective_dynamic = {
        // The first library to load supplies a name.
        let loaded = loaded.map(|mut order| {
            order.retain(|id| loader_scope.retained_dsos.contains(id));
            order
        });
        let retained = loaded.as_ref().unwrap_or(&loader_scope.retained_dsos);
        metadata::effective_dynamic(
            par,
            files,
            dsos,
            resolution,
            import_order,
            naked_dynamic_imports,
            (retained, loaded.is_some()),
            options,
        )
    };
    Ok(DynamicSelection {
        archive_order,
        used_dsos,
        dso_identities,
        retained_dsos: loader_scope.retained_dsos,
        participating_naked: loader_scope.participating_naked,
        effective_dynamic,
    })
}
/// Whether settling dropped --as-needed providers would leave every weak or
/// waived candidate as it is, so no selection is needed: a library linked
/// without --as-needed is never dropped, and outside LLD a shared output
/// records an unresolved import as exactly the import already there.
pub fn settled_without_selection(
    dsos: &[bald_dynamic::SharedObject<'_>],
    resolution: &Resolution<'_>,
    candidates: &[GlobalId],
    (options, dynamic_weak): (SelectionOptions<'_>, Option<bool>),
) -> bool {
    options.unresolved.undef_action == bald_args_elf::UndefAction::Fail
        && candidates.iter().all(|id| {
            let global = &resolution.globals[id.index()];
            let bald_resolve_types::Definition::Dynamic { source, sym_type, size, weak } = global.def else {
                return false;
            };
            match source.dso() {
                Some(dso) => !dsos[dso.index()].as_needed,
                None => {
                    !options.lld
                        && options.unresolved.shared
                        && !(weak && dynamic_weak == Some(false))
                        && size == 0
                        && sym_type == global.unresolved_type()
                }
            }
        })
}

#[cfg(test)]
mod tests {
    use super::RefFlags;
    use std::sync::atomic::AtomicU16;

    #[test]
    fn consuming_atomic_flags_reuses_the_table() {
        let values = [0, RefFlags::DIRECT | RefFlags::WEAK_CODE_ZERO, u16::MAX];
        let mut flags = Vec::with_capacity(8);
        flags.extend(values.map(AtomicU16::new));
        let allocation = flags.as_ptr().cast::<RefFlags>();
        let flags = RefFlags::from_atomic(flags);
        assert_eq!(flags.as_ptr(), allocation);
        assert!(flags.iter().map(|flag| flag.0).eq(values));
    }
}
