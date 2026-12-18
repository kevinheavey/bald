use bald_elf_abi::Sym;
use bald_input_types::InputSymbolId;
use bald_layout_assign_symbols::compact_global_records;

#[test]
fn local_first_order_and_origins_survive_empty_chunks_and_a_partial_tail() {
    for workers in [1, 4] {
        check_compaction(workers);
    }
}

fn check_compaction(workers: usize) {
    const N: usize = 4096;
    let records: Vec<_> = (0..3 * N + 17).map(|i| (!(N..2 * N).contains(&i) && i % 7 != 0).then_some(i)).collect();
    let reversed: Vec<_> = (0..records.len()).rev().collect();
    let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
    let local = |&i: &usize| i < N || (i >= 3 * N && i % 2 == 0);
    for order in [&[][..], &reversed] {
        let mut expected: Vec<_> = records.iter().flatten().copied().collect();
        if !order.is_empty() {
            expected.reverse();
        }
        expected.sort_by_key(|i| !local(i));
        for keep in [false, true] {
            let (symbols, origins, locals) = bald_test_support_par::install(&pool, |par| {
                compact_global_records(par, &records, order, keep, local, |i, is_local| {
                    let sym = Sym {
                        st_name: i as u32,
                        st_info: u8::from(!is_local) << 4,
                        st_other: 0,
                        st_shndx: 1,
                        st_value: 0,
                        st_size: 0,
                    };
                    ((sym, &[]), Some(InputSymbolId::from_usize_unchecked(1, i)))
                })
            });
            assert_eq!(symbols.len(), expected.len());
            assert_eq!(locals, expected.partition_point(local));
            assert_eq!(origins.len(), if keep { symbols.len() } else { 0 });
            for (slot, &i) in expected.iter().enumerate() {
                let sym = symbols[slot].0;
                assert_eq!(sym.st_name as usize, i);
                assert_eq!(sym.binding() == 0, local(&i));
                if keep {
                    assert_eq!(origins[slot], Some(InputSymbolId::from_usize_unchecked(1, i)));
                }
            }
        }
    }
}
