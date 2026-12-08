//! Differential comparison of the production ELF object worklist with fresh
//! command-line scans. An edge represents a strong reference to its unique
//! provider. All 65,536 directed graphs on the four owners are exercised.
use bald_elf_replace_reach::archive::select;

#[test]
fn archive_selection_matches_command_line_scans() {
    for (eager, positions) in [(1, [0, 1, 1, 1]), (1, [1, 0, 2, 3]), (2, [0, 2, 1, 3]), (2, [0, 3, 1, 1])] {
        for graph in 0..=u16::MAX {
            let edges = |i: usize| ((graph >> (4 * i)) & 15) as u8;
            let mut demands = 0u8;
            let mut expected = [false; 4];
            for at in 0..4 {
                loop {
                    let previous = expected;
                    for i in 0..4 {
                        if positions[i] == at && (i < eager || demands & (1 << i) != 0) {
                            expected[i] = true;
                            demands |= edges(i);
                        }
                    }
                    if expected == previous {
                        break;
                    }
                }
            }
            let mut actual = [false; 4];
            let resolved = select::<Vec<_>>(eager, &mut actual, Some(&positions), |i, visit| {
                for j in 0..4 {
                    if edges(i) & (1 << j) != 0 {
                        visit(j);
                    }
                }
                Some(())
            })
            .unwrap();
            assert_eq!(actual, expected, "graph {graph:x}, positions {positions:?}");
            assert_eq!(resolved, (0..4).all(|i| demands & (1 << i) == 0 || expected[i]));
        }
    }
}
