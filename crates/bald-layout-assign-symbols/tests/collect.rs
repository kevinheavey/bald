use bald_input_types::SymbolValue;
use bald_layout_assign_symbols::{Indexed, collect_global_records};
use bald_resolve_types::Global;

#[test]
fn paired_slices_use_local_offsets_and_publish_in_global_order() {
    // 1025 cuts a run one symbol into a bitmap word. The last partial
    // run extends past the end of the bitmap, into live globals.
    let skipped = [0, 63, 64, 1023, 1024, 1026, 2047];
    let mut swept = [0u64; 32];
    for i in skipped {
        swept[i / 64] |= 1 << (i % 64);
    }
    for threads in [1, 4] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
        for (count, run) in [(0, 1), (1024, 0), (2049, 1), (2051, 1025), (2051, usize::MAX)] {
            let names: Vec<_> = (0..count).map(usize::to_le_bytes).collect();
            let mut globals: Vec<_> = names.iter().map(|name| Global::undefined(name)).collect();
            let mut values: Vec<_> = (0..count + 3).map(|i| SymbolValue::resolved(i as u64 + 1)).collect();
            let records = bald_test_support_par::install(&pool, |par| {
                collect_global_records(
                    par,
                    (&mut globals, &mut values),
                    &swept,
                    run,
                    |i, (global, value)| {
                        assert_eq!(global.name(), i.to_le_bytes());
                        assert!(!global.variant_cc);
                        assert_eq!(value.resolved_value(), i as u64 + 1);
                        global.variant_cc = true;
                        *value = SymbolValue::resolved(!(i as u64));
                        Ok(Some(i))
                    },
                    |_, _| {},
                    Indexed,
                )
            })
            .unwrap();
            assert_eq!(records.len(), count);
            for (i, value) in values.iter().enumerate() {
                let written = i < count && !skipped.contains(&i);
                assert_eq!(value.resolved_value(), if written { !(i as u64) } else { i as u64 + 1 });
                if i < count {
                    assert_eq!(globals[i].variant_cc, written);
                    assert_eq!(records[i], written.then_some(i));
                }
            }
        }
    }
}

#[test]
fn sweep_and_worker_failure_do_not_skip_the_next_record() {
    bald_test_support_par::par(|par| {
        let mut swept = [0u64; 32];
        swept[15] = u64::MAX;
        for fail in [false, true] {
            let mut globals: Vec<_> = (0..2049).map(|_| Global::undefined(b"g")).collect();
            let mut values = vec![SymbolValue::ZERO; 2049];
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
                |_, _| {},
                Indexed,
            );
            for (i, value) in values.iter().enumerate() {
                let active = !(960..1024).contains(&i);
                assert_eq!(value.resolved_value(), if active { i as u64 + 1 } else { 0 });
            }
            if fail {
                assert_eq!(result.unwrap_err().to_string(), "second chunk");
            } else {
                let rows = result.unwrap();
                assert_eq!(rows.len(), 2049);
                for (i, row) in rows.iter().enumerate() {
                    assert_eq!(*row, (i.is_multiple_of(2) && !(960..1024).contains(&i)).then_some(i));
                }
            }
        }
    });
}

#[test]
#[should_panic(expected = "missing symbol values")]
fn missing_value_chunk_is_rejected_before_publication() {
    bald_test_support_par::par(|par| {
        let mut globals = [Global::undefined(b"g")];
        let _ =
            collect_global_records(par, (&mut globals, &mut []), &[], 1024, |_, _| Ok(None::<()>), |_, _| {}, Indexed);
    });
}

#[test]
fn compaction_preserves_symbol_and_origin_order_across_chunks() {
    use bald_elf_abi::Sym;
    use bald_input_types::InputSymbolId;
    use bald_layout_assign_symbols::compact_global_records;

    let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
    let count = 4 * 4096 + 13;
    let records: Vec<_> = (0..count).map(|i| (i / 4096 != 1 && i % 5 != 0).then_some(i)).collect();
    let reversed: Vec<_> = records.iter().copied().rev().collect();
    let local = |i: &usize| i / 4096 == 0 || i / 4096 >= 3 && i.is_multiple_of(2);
    for records in [&records, &reversed] {
        let mut expected: Vec<_> = records.iter().copied().flatten().collect();
        expected.sort_by_key(|i| !local(i));
        for keep in [false, true] {
            let (symbols, origins, locals) = bald_test_support_par::install(&pool, |par| {
                compact_global_records(par, records, keep, local, |i, is_local| {
                    let sym = Sym {
                        st_name: i as u32,
                        st_info: is_local.into(),
                        st_other: 0,
                        st_shndx: 0,
                        st_value: 0,
                        st_size: 0,
                    };
                    ((sym, b"name"), Some(InputSymbolId::from_usize_unchecked(1, i)))
                })
            });
            assert_eq!(symbols.len(), expected.len());
            assert_eq!(locals, expected.iter().take_while(|i| local(i)).count());
            assert_eq!(origins.len(), if keep { expected.len() } else { 0 });
            for (slot, &i) in expected.iter().enumerate() {
                let sym = symbols[slot].0;
                assert_eq!(sym.st_name as usize, i);
                assert_eq!(sym.st_info != 0, slot < locals);
                if keep {
                    assert_eq!(origins[slot], Some(InputSymbolId::from_usize_unchecked(1, i)));
                }
            }
        }
    }
}
