use bald_archive_extract::Frontier;
use bald_pe_extract_queue::{Walk, walk};
use bald_pe_extract_steps::{Parsed, Step};
use bald_pe_extract_types::ArchiveSymbols;
use bald_pe_library_index::LibraryIndex;
use std::sync::Arc;

const NAMES: usize = 60_000;

fn parsed(defined: Vec<usize>, undefined: Vec<usize>) -> Arc<Parsed> {
    let symbols = Arc::new(ArchiveSymbols { defined, undefined, ..Default::default() });
    Arc::new(Parsed { symbols, ..Default::default() })
}

/// Large libraries next to each other on the command line are read by every
/// worker, and load what one after another they do, in the same order.
#[test]
fn libraries_read_together_load_what_they_do_one_by_one() {
    // Each offers its own part of the names, and many that others do, some
    // twice. Every third one is walked by name.
    let libraries: Vec<LibraryIndex> = (0..9)
        .map(|slot: usize| {
            let entries: Vec<_> =
                (0..24_000).map(|at| ((at * (2 * slot + 1) + slot * 5_000) % NAMES, (slot, (at / 7) as u64))).collect();
            let positions = if slot.is_multiple_of(3) { (0..entries.len()).collect() } else { Vec::new() };
            LibraryIndex { entries, positions, pairs: Vec::new() }
        })
        .collect();
    let spelling: Vec<[u8; 4]> = (0..24_000u32).map(|at| at.wrapping_mul(0x9e37_79b9).to_be_bytes()).collect();
    let first = parsed((0..NAMES).step_by(11).collect(), (0..NAMES).step_by(5).collect());
    let second = parsed((3..NAMES).step_by(13).collect(), (1..NAMES).step_by(7).collect());
    let selected = |threads: usize| {
        let command_line = [Step::Object(&first)]
            .into_iter()
            .chain((0..8).map(Step::Library))
            .chain([Step::Object(&second), Step::Library(8)])
            .collect();
        let plan = Walk {
            symbol_count: NAMES,
            defined: vec![2, 4],
            command_line,
            deferred_libraries: &[],
            stage_two: &[],
            fallbacks: false,
            banned: &Default::default(),
            late_exports: &Default::default(),
        };
        let index = |slot: usize| Some(&libraries[slot]);
        let name = |_, at: usize| &spelling[at][..];
        // A member defines what it is loaded for, and refers to other names.
        let load =
            |_, &reason: &usize, _: &Frontier<'_>| Ok(parsed(vec![reason], vec![(reason * 31 + 17) % NAMES, reason]));
        let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
        bald_test_support_par::install(&pool, |par| walk(par, plan, (index, name), load)).unwrap()
    };
    let (alone, together) = (selected(1), selected(4));
    assert!(alone.order.len() > 5_000, "{}", alone.order.len());
    assert!(alone.order == together.order);
    assert!(alone.missed == together.missed && alone.suspects == together.suspects);
}
