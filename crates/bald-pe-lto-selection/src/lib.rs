//! Resolve real IR COMDATs against native inputs before LLVM optimizes them.
pub mod weak;
use anyhow::{Result, bail};
use bald_coff::CoffObject;
use bald_coff_types::{
    IMAGE_SCN_CNT_CODE, IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_STATIC, IMAGE_SYM_CLASS_WEAK_EXTERNAL, SymbolId,
};
use bald_llvm_lto_bridge::Probe;
use bald_pe_comdat::{Comdat, Key, LeaderSelection, lto_roles};
use bald_pe_comdat_select::select_comdats;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::VecDeque;

#[derive(Default)]
pub struct Selection {
    pub strong: bald_pe_lto_policy::Selection,
    pub weak: weak::Selection,
    pub native: FxHashMap<usize, VecDeque<Vec<Option<bool>>>>,
    pub mingw: bool,
    pub gnu_ld: bool,
    /// Duplicate COMDATs keep their first copy under FORCE:MULTIPLE.
    pub force_multiple: bool,
    pub duplicate_weak: bool,
    pub duplicates: Vec<bald_pe_warning::Warning>,
    pub directives: Vec<u8>,
}
impl Selection {
    /// Whether it changes no object.
    pub fn is_empty(&self) -> bool {
        self.native.is_empty() && self.strong.is_empty() && self.weak.is_empty()
    }
    pub fn select_weak(
        &mut self,
        native: &[&CoffObject<'_>],
        bindings: &bald_pe_lto_support::symbols::Bindings,
        positions: &[usize],
    ) -> Result<Vec<(usize, Vec<u8>)>> {
        let rejected = self.weak.select(native, bindings, positions);
        if self.duplicate_weak {
            if !self.force_multiple
                && let Some(first) = self.weak.duplicates.first()
            {
                bail!("{first}");
            }
            self.duplicates.extend(self.weak.duplicates.iter().cloned());
        }
        Ok(rejected)
    }
    pub fn select(
        &mut self,
        par: &bald_par::Par,
        native: &[&CoffObject<'_>],
        probes: &[Probe<'_>],
        positions: (&[usize], &[usize]),
        weak: &bald_pe_lto_support::symbols::Bindings,
    ) -> Result<Vec<(usize, Vec<u8>)>> {
        self.directives.clear();
        self.duplicates.clear();
        let mut rejected = self.select_weak(native, weak, positions.0)?;
        let mut objects = native
            .iter()
            .map(|o| -> Result<_> {
                let mut object = CoffObject::parse(o.name.clone(), o.data)?;
                self.strong.apply(&mut object)?;
                self.weak.apply(&mut object);
                Ok(object)
            })
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let lost = weak_names(&rejected);
        for probe in probes {
            let mut object = CoffObject::parse(format!("<lto-selection:{}>", probe.module), probe.bytes)?;
            let targets = object
                .symbols
                .iter()
                .enumerate()
                .filter_map(|(index, symbol)| {
                    (symbol.storage_class == IMAGE_SYM_CLASS_WEAK_EXTERNAL
                        && lost.contains(&(probe.module, object.symbol_name(&symbol))))
                    .then(|| object.weak_external(SymbolId::from_usize_unchecked(index)).map(|(target, _)| target))
                    .flatten()
                })
                .collect::<Vec<_>>();
            for target in targets {
                object.symbols.change()[target.index()].storage_class = IMAGE_SYM_CLASS_STATIC;
            }
            for (index, section) in object.sections.iter().enumerate() {
                if object.section_name_at(index) == b".drectve" {
                    self.directives.extend_from_slice(object.section_data(section));
                    self.directives.push(b' ');
                }
            }
            objects.push(object);
        }
        let mut order: Vec<_> = (0..objects.len()).collect();
        order.sort_by_key(|&index| {
            if index < native.len() { positions.0[index] } else { positions.1[probes[index - native.len()].module] }
        });
        let mut inverse = vec![0; order.len()];
        let mut objects: Vec<_> = objects.into_iter().map(Some).collect();
        let objects: Vec<_> = order
            .into_iter()
            .enumerate()
            .map(|(position, index)| {
                inverse[index] = position;
                objects[index].take().unwrap()
            })
            .collect();
        let mut roles = lto_roles(&objects, &inverse[native.len()..])?;
        // Probe codegen also invents .refptr and literal COMDATs. They have
        // no IR group to reject or preserve, and the final codegen may emit
        // a different set. Leave their native copies for final selection too.
        let ir_groups: FxHashSet<_> = probes.iter().flat_map(Probe::comdats).collect();
        for (row, object) in roles.iter_mut().zip(&objects) {
            for role in row {
                if matches!(role, Some(Comdat::Leader { key, .. }) if !ir_groups.contains(key.name(object))) {
                    *role = None;
                }
            }
        }
        if ask_for_optimized(&objects, &roles, probes, &inverse[native.len()..]) {
            return Ok(rejected);
        }
        // Native NODUPLICATES and IR selectany contributions elect their
        // first copy before final COFF selection. Probe codegen's different
        // selection modes must not turn this election into a mismatch error.
        let mut native_strong = FxHashMap::default();
        let mut counts = FxHashMap::<&[u8], (usize, bool)>::default();
        for &index in &inverse[..native.len()] {
            for (section, role) in roles[index].iter().enumerate() {
                if let Some(Comdat::Leader { key, selection }) = role {
                    let key = key.name(&objects[index]);
                    counts.entry(key).or_default().1 = true;
                    if *selection == bald_pe_comdat::LeaderMode::NO_DUPLICATES {
                        native_strong.entry(key).or_insert((index, section));
                    }
                }
            }
        }
        if !native_strong.is_empty() {
            elect_selectany(
                &mut roles,
                &native_strong,
                |index, key| key.name(&objects[index]),
                probes.iter().enumerate().map(|(i, probe)| (inverse[native.len() + i], probe.module)),
                &mut rejected,
            );
        }
        for (row, object) in roles.iter().zip(&objects) {
            for role in row {
                if let Some(Comdat::Leader { key, .. }) = role {
                    counts.entry(key.name(object)).or_default().0 += 1;
                }
            }
        }
        let force = self.force_multiple.then_some(&mut self.duplicates);
        let mut warnings = Vec::new();
        let kept = if self.gnu_ld {
            bald_pe_comdat_select::select_comdats_gnu(par, &objects, &roles, None, force, &mut warnings)
        } else {
            select_comdats(par, &objects, &roles, self.mingw, force)
        }?;
        self.duplicates.extend(warnings);
        if self.weak.has_losers() {
            let lost = &weak_names(&rejected);
            let aliases = probes.iter().enumerate().flat_map(|(i, probe)| {
                let (object, kept) = (&objects[inverse[native.len() + i]], &kept[inverse[native.len() + i]]);
                (object.symbols.iter().enumerate()).filter_map(move |(index, symbol)| {
                    let name = object.symbol_name(&symbol);
                    let kept = if symbol.storage_class == IMAGE_SYM_CLASS_WEAK_EXTERNAL {
                        let (target, _) = object.weak_external(SymbolId::from_usize_unchecked(index))?;
                        let section = object.symbols.get(target.index())?.section_number;
                        section <= 0 || kept[section as usize - 1]
                    } else if symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL && symbol.section_number > 0 {
                        kept[symbol.section_number as usize - 1]
                    } else {
                        return None;
                    };
                    (!lost.contains(&(probe.module, name))).then_some((name, kept))
                })
            });
            self.weak.restore(native, aliases);
        }
        self.native.clear();
        for (i, object) in native.iter().enumerate() {
            self.native.entry(object.data.as_ptr() as usize).or_default().push_back(
                roles[inverse[i]]
                    .iter()
                    .zip(&kept[inverse[i]])
                    .map(|(role, keep)| match role {
                        // A kept native associate must still follow its parent
                        // during GC; recording `true` would make it independent.
                        Some(Comdat::Associative { .. }) if *keep => None,
                        _ => role.is_some().then_some(*keep),
                    })
                    .collect(),
            );
        }
        for (i, probe) in probes.iter().enumerate() {
            let index = inverse[native.len() + i];
            for (role, keep) in roles[index].iter().zip(&kept[index]) {
                if let Some(Comdat::Leader { key, .. }) = role {
                    let key = key.name(&objects[index]);
                    if !keep {
                        rejected.push((probe.module, key.to_vec()));
                    } else if let Some(&(count, native)) = counts.get(key)
                        && count > 1
                    {
                        if self.mingw || native {
                            // Separate native contributions and MinGW weak
                            // winners can outlive the selected copy's local user.
                            probe.preserve_comdat(key);
                        } else {
                            // Shared IR-only MSVC groups are one LTO definition;
                            // their selection must not inhibit internalization.
                            probe.select_comdat(key);
                        }
                    }
                }
            }
        }
        Ok(rejected)
    }
}

/// Ask for the optimized code of the quick probes that the selection may
/// depend on: a rule other than ANY compares sizes, and those of data are the
/// same without optimization, or contents, which LLVM may compute.
fn ask_for_optimized(
    objects: &[CoffObject<'_>],
    roles: &[Vec<Option<Comdat>>],
    probes: &[Probe<'_>],
    positions: &[usize],
) -> bool {
    // The names whose copies are compared, and whether by contents.
    let mut rules = FxHashMap::<&[u8], bool>::default();
    for (role, object) in
        roles.iter().zip(objects).flat_map(|(roles, object)| roles.iter().map(move |role| (role, object)))
    {
        if let Some(Comdat::Leader { key, selection }) = role
            && (selection.content_sensitive() || selection.rule() == LeaderSelection::AutoRtfmAny)
        {
            *rules.entry(key.name(object)).or_default() |= selection.rule() == LeaderSelection::ExactMatch;
        }
    }
    if rules.is_empty() {
        return false;
    }
    let mut ask = false;
    for (probe, &index) in probes.iter().zip(positions).filter(|(probe, _)| probe.is_quick()) {
        let depends = objects[index].sections.iter().zip(&roles[index]).any(|(section, role)| {
            matches!(role, Some(Comdat::Leader { key, .. }) if rules.get(key.name(&objects[index])).is_some_and(|&contents| {
                contents || section.characteristics & IMAGE_SCN_CNT_CODE != 0
            }))
        });
        if depends {
            probe.needs_optimized();
            ask = true;
        }
    }
    ask
}

/// The rejected weak names, which a leading NUL tells from COMDATs, by module.
fn weak_names(rejected: &[(usize, Vec<u8>)]) -> FxHashSet<(usize, &[u8])> {
    rejected.iter().filter_map(|(module, name)| Some((*module, name.strip_prefix(b"\0")?))).collect()
}

fn elect_selectany<'a>(
    roles: &mut [Vec<Option<Comdat>>],
    native: &FxHashMap<&'a [u8], (usize, usize)>,
    name: impl Fn(usize, Key) -> &'a [u8],
    probes: impl Iterator<Item = (usize, usize)>,
    rejected: &mut Vec<(usize, Vec<u8>)>,
) {
    for (index, module) in probes {
        for section in 0..roles[index].len() {
            if let Some(Comdat::Leader { key, selection }) = roles[index][section]
                && selection.is_any()
                && let key = name(index, key)
                && let Some(&(native_index, native_section)) = native.get(key)
            {
                if native_index < index {
                    rejected.push((module, key.to_vec()));
                    roles[index][section] = Some(Comdat::Discarded);
                } else {
                    roles[native_index][native_section] = Some(Comdat::Discarded);
                }
            }
        }
    }
}

#[cfg(test)]
mod ordered {
    use super::{Comdat, FxHashMap, Key, elect_selectany, weak_names};

    #[test]
    fn weak_names_are_those_of_their_module_and_not_its_comdats() {
        let name = |i: usize| [["", "\0"][i % 2], ["a", "b", "\0a"][i % 3]].concat().into_bytes();
        let rejected: Vec<_> = (0..40).filter(|i| i % 7 != 0).map(|i| (i % 5, name(i))).collect();
        let lost = weak_names(&rejected);
        for module in 0..6 {
            for symbol in [b"a".as_slice(), b"b", b"c", b"\0a", b""] {
                let scan = |(at, name): &(usize, Vec<u8>)| *at == module && name.strip_prefix(b"\0") == Some(symbol);
                assert_eq!(lost.contains(&(module, symbol)), rejected.iter().any(scan));
            }
        }
    }

    #[test]
    fn native_and_ir_selectany_keep_the_first_input_contribution() {
        for native_first in [true, false] {
            let native_index = usize::from(!native_first);
            let ir_index = 1 - native_index;
            let mut roles = vec![Vec::new(); 2];
            roles[native_index] = vec![Some(Comdat::Leader {
                key: Key::symbol(0),
                selection: bald_pe_comdat::LeaderMode::NO_DUPLICATES,
            })];
            roles[ir_index] =
                vec![Some(Comdat::Leader { key: Key::symbol(0), selection: bald_pe_comdat::LeaderMode::ANY })];
            let native = FxHashMap::from_iter([(b"s".as_slice(), (native_index, 0))]);
            let mut rejected = Vec::new();
            elect_selectany(&mut roles, &native, |_, _| b"s", [(ir_index, 7)].into_iter(), &mut rejected);
            assert!(matches!(roles[0][0], Some(Comdat::Leader { .. })));
            assert!(matches!(roles[1][0], Some(Comdat::Discarded)));
            assert_eq!(rejected, if native_first { vec![(7, b"s".to_vec())] } else { Vec::new() });
        }
    }
}
