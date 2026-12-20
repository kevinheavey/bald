use bald_elf_replace_elf::Symbol;
use rayon::prelude::ParallelIterator as _;

/// The rows of `symbols` that `keep` retains, in table order. With room
/// for `spare` more, the changed objects' own: a table of a million
/// entries is not copied to add the first of them.
pub(crate) fn retained(
    par: &bald_par::Par,
    symbols: &[Symbol],
    global: bool,
    spare: usize,
    keep: &(impl Fn(&Symbol, bool) -> Result<Option<Symbol>, String> + Sync),
) -> Result<Vec<Symbol>, String> {
    const CHUNK: usize = 1 << 13;
    if symbols.len() <= CHUNK || rayon::current_num_threads() == 1 {
        // Filter straight into the result. Start with one chunk so a
        // sparse table need not reserve space for every discarded row.
        let mut rows = Vec::with_capacity(symbols.len().min(CHUNK) + spare);
        for symbol in symbols {
            if let Some(kept) = keep(symbol, global)? {
                // Cap geometric growth at the largest possible result,
                // including the rows the changed inputs will append.
                if rows.len() == rows.capacity() {
                    let remaining = symbols.len() - rows.len() + spare;
                    rows.reserve_exact(rows.len().min(remaining));
                }
                rows.push(kept);
            }
        }
        if rows.capacity() - rows.len() < spare {
            // Copy only the survivors. Reallocating the buffer can copy
            // a large unused tail when most of the input is discarded.
            let mut fresh = Vec::with_capacity(rows.len() + spare);
            fresh.extend_from_slice(&rows);
            return Ok(fresh);
        }
        return Ok(rows);
    }
    let share = |share: &[Symbol]| -> Result<Vec<Symbol>, String> {
        share.iter().filter_map(|symbol| keep(symbol, global).transpose()).collect()
    };
    let shares: Vec<_> = par.chunks(symbols, CHUNK).map(share).collect();
    let shares: Vec<Vec<Symbol>> = shares.into_iter().collect::<Result<_, _>>()?;
    let total: usize = shares.iter().map(Vec::len).sum();
    let mut kept = Vec::with_capacity(total + spare);
    // Avoid dispatching a second parallel pass for a single chunk
    // of survivors. Large copies still run across the pool.
    if total <= CHUNK {
        for share in &shares {
            kept.extend_from_slice(share);
        }
    } else {
        bald_parallel_write::append_runs(par, None, &mut kept, shares.iter().map(Vec::as_slice));
    }
    Ok(kept)
}

#[test]
fn retained_preserves_order_and_spare_capacity_across_the_parallel_threshold() {
    bald_test_support_par::par(|par| {
        for n in [0, 1, 8_191, 8_192, 8_193, 16_383, 16_384, 16_385] {
            let symbols: Vec<_> = (0..n).map(|name| Symbol { name, ..Symbol::default() }).collect();
            let rows = retained(par, &symbols, true, 17, &|s, _| Ok(Some(*s))).unwrap();
            assert_eq!(rows, symbols);
            assert!(rows.capacity() >= rows.len() + 17);
        }
    });
}

#[test]
fn empty_results_reserve_changed_rows_and_errors_follow_table_order() {
    bald_test_support_par::par(|par| {
        for n in [1, 8_192, 8_193, 16_385] {
            let symbols: Vec<_> = (0..n).map(|name| Symbol { name, ..Symbol::default() }).collect();
            let rows = retained(par, &symbols, false, 17, &|_, _| Ok(None)).unwrap();
            assert!(rows.is_empty() && rows.capacity() >= 17);
            let error = retained(par, &symbols, false, 17, &|symbol, global| {
                assert!(!global);
                if symbol.name.is_multiple_of(8_192) { Err(symbol.name.to_string()) } else { Ok(Some(*symbol)) }
            })
            .unwrap_err();
            assert_eq!(error, "0");
        }
    });
}

#[test]
fn retained_can_skip_an_entire_chunk_between_changed_rows() {
    let symbols: Vec<_> = (0..24_577).map(|name| Symbol { name, ..Symbol::default() }).collect();
    let keep = |symbol: &Symbol, global: bool| {
        assert!(global);
        let index = symbol.name;
        let selected = index < 8_192 || (index >= 16_384 && index.is_multiple_of(3));
        Ok(selected.then_some(Symbol { value: u64::from(index) + 1, ..*symbol }))
    };
    let expected = symbols.iter().filter_map(|s| keep(s, true).unwrap());
    bald_test_support_par::par(|par| {
        let rows = retained(par, &symbols, true, 71, &keep).unwrap();
        assert!(rows.capacity() >= rows.len() + 71);
        assert!(rows.into_iter().eq(expected));
    });
}

#[test]
fn a_large_edit_can_append_every_new_row_without_reallocating() {
    bald_test_support_par::par(|par| {
        for (count, keep, extra) in [(35_000, 9_000, 26_000), (100_091, 100_090, 4_096)] {
            let symbols: Vec<_> = (0..count).map(|name| Symbol { name, ..Symbol::default() }).collect();
            let mut rows = retained(par, &symbols, false, extra, &|s, _| Ok((s.name < keep).then_some(*s))).unwrap();
            assert_eq!(rows, symbols[..keep as usize]);
            let capacity = rows.capacity();
            rows.extend_from_slice(&symbols[..extra]);
            assert_eq!(rows.capacity(), capacity);
            assert_eq!(rows.len(), keep as usize + extra);
        }
    });
}
