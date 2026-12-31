use super::{Batch, Binned, IslandSection, OutputSectionId, Pads, VENEER_SIZE};
use bald_elf_types::SHF_ALLOC;
use bald_test_support_output_section::section;
use bald_veneer_boundaries::group_boundary;
use bald_veneer_ranges::AllocatedRanges;

const BASE: u64 = 0x40_0000;
const RANGE: u64 = 128;
const OUTPUT: OutputSectionId = OutputSectionId::from_u32(0);

// A long input starts at the first call. Its next boundary is out of
// reach, forcing a group before the call. One external target forces a
// veneer. A backward call initially fits but can lose reach as a result.
fn check(first: u64, gap: u64, slack: u64, aliased: bool) {
    let unaligned = !first.is_multiple_of(8);
    let margin = RANGE / 2;
    let position = group_boundary(first, RANGE - margin, |limit| (first < limit).then_some(first)).unwrap();
    assert!(position == first);
    let end = position + RANGE - margin;
    let target = BASE + first + gap - RANGE + slack;
    let code = SHF_ALLOC | bald_elf_types::SHF_EXECINSTR;
    let sections = [
        section(b"", code, 1, 512, 8, BASE),
        section(b"", code, 1, 512, 4, if aliased { target } else { BASE + 0x800 }),
    ];
    let allocated = AllocatedRanges::new(&sections);
    let island = IslandSection {
        output: OUTPUT,
        alignment: 8,
        granule: 8,
        phase: 0,
        positions: vec![],
        counts: vec![],
        anchors: vec![],
        wide: vec![],
    };
    let batch = Batch {
        section: &island,
        osec: &sections[0],
        owners: &allocated,
        pads: &Pads::default(),
        ppc64: false,
        stride: VENEER_SIZE,
        range: RANGE,
        lower: 0,
        end,
        position,
    };
    // The third call falls exactly at the exclusive batch end.
    let rows = [
        Binned { index: 0, site: BASE + first, target: BASE + 0x800, direct: false, short: false },
        Binned { index: 1, site: BASE + first + gap, target, direct: false, short: false },
        Binned { index: 2, site: BASE + end, target: BASE + 0x808, direct: false, short: false },
    ];
    let bins = bald_test_support_par::par(|par| {
        use bald_veneer_bins::{Bins, Call, Origin};
        let calls = rows.map(|row| Call {
            index: row.index,
            out_sec: OUTPUT,
            site: row.site,
            target: row.target,
            origin: Origin::UNKNOWN,
        });
        Bins::new(
            par,
            &[calls.to_vec()],
            &[0, calls.len()],
            &[OUTPUT],
            &sections,
            bald_veneer_bins::BranchReach::for_target(RANGE as i64, false),
        )
    });
    let rows = bins.between(OUTPUT, 0, end);
    assert!(rows.len() == 3);
    // One part, distinct targets. Every requested index adds one key.
    let mut crossing = 0;
    let (needed, count, bytes) = batch.reserve(&mut crossing, |crossing| {
        let mut needed = [false; 3];
        let mut count = 0;
        let left = batch.scan(rows, crossing, |call| {
            needed[call.index as usize] = true;
            count += 1;
        });
        (needed, count, left)
    });
    let padding = if unaligned { 4 } else { 0 };
    let one_slot = if unaligned { 24 } else { 16 };
    let reroute = aliased || slack < one_slot;
    assert!(needed[0] && !needed[2]);
    assert!(needed[1] == reroute);
    assert!(count == 1 + usize::from(reroute));
    assert!(bytes == one_slot + 16 * u64::from(reroute));
    assert!(bytes <= margin);
    let in_reach = |site, dest| (-128..128).contains(&(i128::from(dest) - i128::from(site)));
    let placed = IslandSection {
        positions: vec![position],
        counts: vec![count],
        anchors: vec![None],
        wide: vec![false],
        ..island
    };
    let final_first = BASE + first + super::preceding_shift(&placed, first, VENEER_SIZE);
    let slot = placed.first_slot(BASE + position, 0, VENEER_SIZE);
    assert!(final_first == BASE + first + bytes);
    assert!(slot == BASE + position + padding);
    assert!(in_reach(final_first, slot));
    assert!(in_reach(final_first + gap, if reroute { slot + 16 } else { target }));
    // Keep both route lengths concrete through publication.
    if in_reach(final_first + gap, target) {
        publish::<false>(sections, placed, final_first, gap, slot, target);
    } else {
        publish::<true>(sections, placed, final_first, gap, slot, target);
    }
}

// Supply exact routes for this settled batch, retaining excess capacity if
// the overlapping target happened to stay in reach. Exercise publication.
fn publish<const INDIRECT: bool>(
    mut sections: [super::OutputSection; 2],
    placed: IslandSection,
    site: u64,
    gap: u64,
    slot: u64,
    target: u64,
) {
    use super::{IslandRef, Islands, RoutedGroup};
    let external = BASE + 0x800;
    let (branches, targets) = if INDIRECT {
        (vec![(site, external), (site + gap, target)], vec![external, target])
    } else {
        (vec![(site, external)], vec![external])
    };
    let group = RoutedGroup { island: IslandRef { section: 0, group: 0 }, targets, parts: vec![branches] };
    let ppc64 = bald_elf_ppc64::ThunkPolicy { toc: 0, power10: false, save_restore: None };
    sections[0].size += site - BASE - placed.positions[0];
    let islands = Islands { range: RANGE as i64, sections: vec![placed], stride: VENEER_SIZE, ..Default::default() };
    let veneers = {
        use super::{CallRoutes, Route, finalize};
        let route =
            Route { ppc64, counts: vec![vec![group.targets.len()]], groups: vec![group], pads: Pads::default() };
        let mut redirects = CallRoutes::default();
        let mut veneers = Vec::new();
        bald_test_support_par::par(|par| {
            finalize(par, &sections, &[], &mut veneers, &mut redirects, &islands, &route, RANGE as i64)
        })
        .unwrap();
        assert_eq!(redirects.get_at(site, || site - BASE), Some(slot));
        assert_eq!(redirects.get_at(site + gap, || site + gap - BASE), INDIRECT.then_some(slot + 16));
        assert!(veneers.iter().all(|v| v.section() == Some(OUTPUT)));
        veneers
    };
    assert!(veneers.len() == 1 + usize::from(INDIRECT));
    let emitted = |at, to| veneers.iter().any(|v| v.address == at && v.target == to);
    assert!(emitted(slot, BASE + 0x800));
    assert!(emitted(slot + 16, target) == INDIRECT);
}

#[test]
fn binned_calls_crossing_a_new_group() {
    for slack in (0..=60).step_by(4) {
        for first in [128, 132] {
            for aliased in [false, true] {
                check(first, 4, slack, aliased);
                check(first, 60, slack, aliased);
            }
        }
    }
}

#[test]
fn forward_batches_match_individual_reach_checks() {
    // All sites move by the sum of the earlier islands. Targets can sit
    // on either side of any one, at an island, or outside this output.
    let code = SHF_ALLOC | bald_elf_types::SHF_EXECINSTR;
    for aliased in [false, true] {
        let sections = [
            section(b".text", code, 1, 512, 8, BASE),
            section(b".other", code, 1, 32, 4, BASE + if aliased { 96 } else { 512 }),
        ];
        let allocated = AllocatedRanges::new(&sections);
        for positions in [vec![], vec![48], vec![48, 96, 96, 192], vec![192; 9]] {
            let island = IslandSection {
                output: OUTPUT,
                alignment: 8,
                granule: 8,
                phase: 0,
                counts: vec![1; positions.len()],
                positions,
                anchors: vec![],
                wide: vec![],
            };
            let batch = Batch {
                section: &island,
                osec: &sections[0],
                owners: &allocated,
                pads: &Pads::default(),
                ppc64: false,
                stride: VENEER_SIZE,
                range: RANGE,
                lower: 192,
                end: 384,
                position: 384,
            };
            let mut rows = vec![];
            for site in [191, 192, 193, 224, 255, 256, 257, 383, 384] {
                for target in BASE - 1..=BASE + 512 {
                    rows.push(Binned {
                        index: rows.len() as u32,
                        site: BASE + site,
                        target,
                        direct: false,
                        short: false,
                    });
                }
            }
            let expected: Vec<_> =
                rows.iter().filter(|row| batch.direct_slack(row, 32).is_none()).map(|r| r.index).collect();
            let mut got = vec![];
            assert_eq!(batch.scan(&rows, 32, |row| got.push(row.index)), u64::MAX);
            assert_eq!(got, expected);
        }
    }
}
