use bald_input_types::SymbolValue;
use bald_layout_assign_symbols::collect_global_records;
use bald_resolve_types::Global;

#[test]
fn sweep_and_worker_failure_do_not_skip_the_next_record() {
    for prefetch in [false, true] {
        bald_parallel_write::set_prefetch_ahead(prefetch);
        check_collection(prefetch);
    }
    bald_parallel_write::set_prefetch_ahead(false);
}

fn check_collection(prefetch: bool) {
    bald_test_support_par::par(|par| {
        let mut swept = [0u64; 32];
        swept[15] = u64::MAX;
        for fail in [false, true] {
            let mut globals: Vec<_> = (0..2048).map(|_| Global::undefined(b"g")).collect();
            let mut values = vec![SymbolValue::ZERO; 2048];
            let reads = std::sync::atomic::AtomicUsize::new(0);
            let result = collect_global_records(
                par,
                (&mut globals, &mut values),
                &swept,
                1024,
                |i, (_, value)| {
                    *value = SymbolValue::resolved(i as u64 + 1);
                    if i == 1024 && fail {
                        anyhow::bail!("second chunk");
                    }
                    Ok(i.is_multiple_of(2).then_some(i))
                },
                |_, _| {
                    reads.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                },
            );
            assert_eq!(reads.into_inner(), if prefetch { (2048 - 64) * 3 } else { 0 });
            for (i, value) in values.iter().enumerate() {
                let active = !(960..1024).contains(&i);
                assert_eq!(value.resolved_value(), if active { i as u64 + 1 } else { 0 });
            }
            if fail {
                assert_eq!(result.unwrap_err().to_string(), "second chunk");
            } else {
                let rows = result.unwrap();
                assert_eq!(rows.len(), 2048);
                for (i, row) in rows.iter().enumerate() {
                    assert_eq!(*row, (i.is_multiple_of(2) && !(960..1024).contains(&i)).then_some(i));
                }
            }
        }
    });
}
