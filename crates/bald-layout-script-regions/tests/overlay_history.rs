use bald_address_domains::Lma;
use bald_layout_merge_types::LoadPermissions;
use bald_layout_script_regions::load_history;
use bald_script_symbol_types::snapshots::{LoadAnchor, LoadTracking, Overlay};

#[test]
fn lld_overlay_delta_stays_with_its_run_time_region() {
    let mut loads = LoadTracking::new(2, false);
    loads.previous = Some((Some(0), None));
    loads.last[1] = Some(LoadAnchor { vma: 0x100, lma: Lma::new(0x8000) });
    loads.last[2] = Some(LoadAnchor { vma: 0x20000000, lma: Lma::new(0x8000000) });
    let overlay = Overlay { group: Some(1), explicit_lma: true, ..Default::default() };
    assert_eq!(
        load_history(&loads, &overlay, (Some(0), None, Some(0)), (true, false), LoadPermissions::READ_WRITE),
        Some(LoadAnchor { vma: 0x100, lma: Lma::new(0x8000) })
    );
    assert_eq!(
        load_history(&loads, &overlay, (Some(1), None, Some(1)), (true, false), LoadPermissions::READ_EXECUTE),
        None
    );
    loads.previous = Some((None, None));
    loads.last[0] = Some(LoadAnchor { vma: 0x100, lma: Lma::new(0x8000) });
    assert_eq!(
        load_history(&loads, &overlay, (None, None, None), (true, false), LoadPermissions::READ_EXECUTE),
        Some(LoadAnchor { vma: 0x100, lma: Lma::new(0x8000) })
    );
    assert_eq!(
        load_history(&loads, &overlay, (Some(1), None, None), (true, false), LoadPermissions::READ_EXECUTE),
        Some(LoadAnchor { vma: 0x100, lma: Lma::new(0x8000) })
    );
    assert_eq!(
        load_history(&loads, &overlay, (Some(1), None, Some(1)), (true, false), LoadPermissions::READ_EXECUTE),
        None
    );
}

#[test]
fn explicit_load_region_only_inherits_matching_permissions() {
    let mut loads = LoadTracking::new(2, false);
    loads.previous = Some((Some(0), Some(1)));
    loads.previous_permissions = Some(LoadPermissions::READ_WRITE);
    let anchor = LoadAnchor { vma: 0x100, lma: Lma::new(0x8000) };
    loads.last[1] = Some(anchor);
    let previous =
        |permissions| load_history(&loads, &Overlay::default(), (Some(0), Some(1), None), (true, false), permissions);
    assert_eq!(previous(LoadPermissions::READ_WRITE), Some(anchor));
    assert_eq!(previous(LoadPermissions::READ_EXECUTE), None);
}
