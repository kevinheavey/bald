use bald_address_domains::Lma;
use bald_layout_merge_types::OutputSection;
use bald_layout_script_output::pass::load_address;
use bald_script_symbol_types::snapshots::{LoadAnchor, LoadTracking, Overlay};

#[test]
fn lld_inherits_the_exact_delta_while_gnu_aligns_and_resets_backwards() {
    let mut section = OutputSection {
        lma: Lma::new(0),
        ..bald_test_support_output_section::section(b".data2".as_slice(), 3, 1, 8, 8, 0x8008)
    };
    // A preceding AT> region resets LLD's offset for every permission class.
    for flags in [2, 3, 6, 7] {
        section.flags = flags;
        assert_eq!(
            load_address(
                (&section, None),
                &Overlay::default(),
                &[],
                (None, None, true),
                (None, Some(LoadAnchor { vma: 0x8000, lma: Lma::new(0x1001) }), None),
                (false, true, false),
                (0, 1),
            )
            .lma
            .get(),
            section.addr
        );
    }
    section.flags = 3;
    for (address, gnu, lld) in [(0x8008, 0x1010, 0x1009), (0x7ff8, 0x7ff8, 0xff9)] {
        section.addr = address;
        for (flavor, expected) in [(false, gnu), (true, lld)] {
            assert_eq!(
                load_address(
                    (&section, None),
                    &Overlay::default(),
                    &[],
                    (None, None, false),
                    (None, Some(LoadAnchor { vma: 0x8000, lma: Lma::new(0x1001) }), None),
                    (false, flavor, false),
                    (0, 1)
                )
                .lma
                .get(),
                expected
            );
            // Explicit AT retains precedence over both inherited policies.
            assert_eq!(
                load_address(
                    (&section, None),
                    &Overlay::default(),
                    &[],
                    (None, None, false),
                    (Some(0x9001), Some(LoadAnchor { vma: 0x8000, lma: Lma::new(0x1001) }), None),
                    (false, flavor, false),
                    (0, 1)
                )
                .lma
                .get(),
                0x9001
            );
        }
    }
    for address in [0, 0x30000000] {
        section.addr = address;
        let region = bald_script_symbol_types::snapshots::Region {
            name: "FLASH".into(),
            origin: 0x8000000,
            length: 0x10000,
            cursor: 0x8000033,
        };
        let overlay = Overlay { group: Some(7), interrupted: true, ..Default::default() };
        for align_with_input in [false, true] {
            let description = bald_script_sections::OutputSection {
                overlay: Some(7),
                lma_region: Some("FLASH".into()),
                align_with_input,
                ..Default::default()
            };
            assert_eq!(
                load_address(
                    (&section, Some(&description)),
                    &overlay,
                    std::slice::from_ref(&region),
                    (None, Some(0), true),
                    (None, None, None),
                    (false, false, false),
                    (3, 8),
                )
                .lma
                .get(),
                if align_with_input { 0x8000036 } else { 0x8000038 },
            );
        }
    }
}

#[test]
fn backwards_warning_is_deduplicated_and_requires_inherited_non_overlay_placement() {
    use bald_layout_script_output::pass::warn_inherited_backwards;
    let section = OutputSection {
        lma: Lma::new(0),
        ..bald_test_support_output_section::section(b".data".as_slice(), 3, 1, 1, 1, 0x20005)
    };
    let script = bald_script_sections::Sections::default();
    for _ in 0..3 {
        warn_inherited_backwards(
            &script,
            (&section, None),
            &Overlay::default(),
            (None, None, Some(LoadAnchor { vma: 0x20008, lma: Lma::new(0x1108) })),
        );
    }
    assert_eq!(script.lazy_warnings.take(), ["dot moved backwards before `.data'"]);
    warn_inherited_backwards(
        &script,
        (&section, None),
        &Overlay::default(),
        (None, None, Some(LoadAnchor { vma: 0x20008, lma: Lma::new(0x20008) })),
    );
    warn_inherited_backwards(
        &script,
        (&section, None),
        &Overlay::default(),
        (Some(0x30000), None, Some(LoadAnchor { vma: 0x20008, lma: Lma::new(0x1108) })),
    );
    warn_inherited_backwards(
        &script,
        (&section, None),
        &Overlay::default(),
        (None, Some(0), Some(LoadAnchor { vma: 0x20008, lma: Lma::new(0x1108) })),
    );
    let output = bald_script_sections::OutputSection { overlay: Some(7), ..Default::default() };
    warn_inherited_backwards(
        &script,
        (&section, Some(&output)),
        &Overlay { group: Some(7), ..Default::default() },
        (None, None, Some(LoadAnchor { vma: 0x20008, lma: Lma::new(0x1108) })),
    );
    assert!(script.lazy_warnings.take().is_empty());
}

/// GNU ld 2.44: a lead without input is never allocated, so it neither
/// inherits the previous section's load offset nor hands it on.
#[test]
fn omitted_overlay_lead_loads_where_it_runs_without_at() {
    for (at, lma) in [(None, 0x40), (Some(0x9000), 0x9000)] {
        let mut loads = LoadTracking::new(0, false);
        loads.last[0] = Some(LoadAnchor { vma: 0xffff_ffff_ffff_0000, lma: Lma::new(0x1000) });
        let mut overlay = Overlay::default();
        let end = bald_layout_script_output::pass::absent_overlay_member(&mut overlay, (&mut loads, 0), 1, (0x40, at));
        assert_eq!(end, 0x40);
        assert_eq!(overlay.lma, lma);
        assert_eq!(loads.last[0], Some(LoadAnchor { vma: 0x40, lma: Lma::new(lma) }));
        assert_eq!(loads.last_end[0], Some(lma));
    }
}

/// GNU ld loads a later overlay member after the last section of its region,
/// an orphan between the members included, or where it runs without one.
#[test]
fn later_overlay_members_follow_the_last_section_of_their_region() {
    let description = bald_script_sections::OutputSection { overlay: Some(7), ..Default::default() };
    let last = |vma, lma| Some(LoadAnchor { vma, lma: Lma::new(lma) });
    for (interrupted, explicit_lma) in [(false, false), (true, false), (false, true), (true, true)] {
        let overlay =
            Overlay { group: Some(7), interrupted, explicit_lma, vma: 0x80, lma: 0x1234, ..Default::default() };
        for (size, last, end, expected) in [
            (0x78, last(0x80, 0x80), Some(0x9c), 0x9c),
            (0x78, last(0xb8, 0xb8), Some(0xc0), 0xc0),
            // It fits below that section. BFD loads it where it runs, which
            // without AT is over the lead.
            (0x38, last(0xb8, 0xb8), Some(0xc0), if explicit_lma { 0x80 } else { 0xc0 }),
            (0x78, None, None, if interrupted || explicit_lma { 0x80 } else { 0x1234 }),
        ] {
            let section = OutputSection {
                lma: Lma::new(0),
                size,
                ..bald_test_support_output_section::section(b".b".as_slice(), 3, 1, 1, 64, 0x80)
            };
            let placed = load_address(
                (&section, Some(&description)),
                &overlay,
                &[],
                (None, None, false),
                (None, last, end),
                (false, false, false),
                (0, 1),
            );
            assert_eq!(
                placed.lma.get(),
                expected,
                "size {size:#x}, last {last:x?}, interrupted {interrupted}, AT {explicit_lma}"
            );
        }
    }
}
