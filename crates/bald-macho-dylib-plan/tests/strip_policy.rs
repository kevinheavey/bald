#![cfg(kani)]

use bald_macho_core::DylibUse;
use bald_macho_dylib::MachoDylib;
use bald_macho_dylib_plan::strip;
use rustc_hash::{FxHashMap, FxHashSet};
use std::mem::ManuallyDrop;

#[kani::proof]
#[kani::unwind(3)]
fn unused_dylib_removal_keeps_explicit_dependencies_and_aligned_use_rows() {
    let (unused, all, marked, automatic, needed, reexport): (bool, bool, bool, bool, bool, bool) = kani::any();
    let mut libraries = ManuallyDrop::new(vec![
        MachoDylib { install_name: "/a".into(), current_version: 11, dead_strippable: marked, ..Default::default() },
        MachoDylib { install_name: "/b".into(), current_version: 22, dead_strippable: true, ..Default::default() },
    ]);
    let mut uses = ManuallyDrop::new(vec![
        DylibUse { autolinked: automatic, needed, reexport, ..Default::default() },
        DylibUse { weak: true, ..Default::default() },
    ]);
    let unused_indices = if unused { &[0][..] } else { &[] };
    let removed = ManuallyDrop::new(strip(
        unused_indices,
        all,
        &mut libraries,
        &mut uses,
        &mut FxHashMap::default(),
        &mut FxHashSet::default(),
    ));
    let keep = !unused || needed || reexport || !(all || marked || automatic);
    assert_eq!(libraries.len(), 1 + usize::from(keep));
    assert_eq!(uses.len(), libraries.len());
    let live = usize::from(keep);
    assert_eq!(libraries[live].current_version, 22);
    assert!(uses[live].weak);
    if keep {
        assert_eq!(libraries[0].current_version, 11);
        assert!(!uses[0].weak);
        assert_eq!(uses[0].needed, needed);
        assert_eq!(uses[0].reexport, reexport);
    }
    assert!(removed.is_empty());
    kani::cover!(keep && unused && all && reexport && !needed);
    kani::cover!(!keep && marked && !all && !automatic);
}
