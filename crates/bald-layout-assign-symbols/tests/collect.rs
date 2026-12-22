use bald_input_types::SymbolValue;
use bald_layout_assign_symbols::collect_global_records;
use bald_resolve_types::Global;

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
        let _ = collect_global_records(par, (&mut globals, &mut []), &[], 1024, |_, _| Ok(None::<()>), |_, _| {});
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
    let reversed: Vec<_> = (0..count).rev().collect();
    let local = |i: &usize| i / 4096 == 0 || i / 4096 >= 3 && i.is_multiple_of(2);
    for order in [&[][..], &reversed[..]] {
        let mut expected: Vec<_> =
            (0..count).filter_map(|i| records[if order.is_empty() { i } else { order[i] }]).collect();
        expected.sort_by_key(|i| !local(i));
        for keep in [false, true] {
            let (symbols, origins, locals) = bald_test_support_par::install(&pool, |par| {
                compact_global_records(par, &records, order, keep, local, |i, is_local| {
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
