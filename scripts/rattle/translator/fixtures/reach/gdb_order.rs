// The real sharded name grouper calls in_ordinal_order after joining
// all waves. Check both the global first occurrence and each CU vector.
use bald_output_gdb_symbols::{Pub, collect};
use bald_par::Par;
use rustc_hash::FxHashMap;

fn name(mut index: usize) -> [u8; 12] {
    let mut result = *b"gdb_aaaaaaaa";
    for byte in &mut result[4..] {
        *byte += (index % 26) as u8;
        index /= 26;
    }
    result
}

fn main() {
    let names: Vec<_> = (0..65537).map(name).collect();
    let cus: FxHashMap<_, _> = (0..128u64).map(|i| (i, i as u32)).collect();
    let types: FxHashMap<_, _> = (128..192u64).map(|i| (i, i as u32 + 200)).collect();
    for n in [0, 32767, 32768, 40 * 16391] {
        let mut expected = vec![Vec::new(); names.len()];
        let mut order = Vec::new();
        let mut units = Vec::new();
        let mut input = Vec::new();
        for i in 0..n {
            if i % 16391 == 0 {
                units.push(input);
                input = Vec::new();
            }
            let key = (i * 179 + 21) % names.len();
            let flags = (i % 256) as u8;
            let offset = (i % 193) as u64;
            input.push(Pub { name: &names[key], flags, unit_offset: offset });
            if offset < 192 {
                if expected[key].is_empty() {
                    order.push(key);
                }
                let cu = if offset < 128 { offset as u32 } else { offset as u32 + 200 };
                expected[key].push((u32::from(flags) << 24) | cu);
            }
        }
        units.push(input);
        units.push(Vec::new());
        for workers in [1, 2, 4] {
            let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
            let actual = Par::install(&pool, |par| collect(par, units.as_slice(), &cus, &types)).unwrap();
            assert_eq!(actual.len(), order.len());
            for (at, (key, values)) in actual.iter().enumerate() {
                let index = order[at];
                assert_eq!(*key, &names[index]);
                assert_eq!(key.as_ptr(), names[index].as_ptr());
                assert_eq!(values.as_slice(), expected[index].as_slice());
            }
        }
    }
    let bad_cus: FxHashMap<_, _> = [(0u64, 0x0100_0000u32)].into_iter().collect();
    let invalid = [vec![Pub { name: b"outside", flags: 0, unit_offset: 0 }]];
    let pool = rayon::ThreadPoolBuilder::new().num_threads(2).build().unwrap();
    assert!(Par::install(&pool, |par| collect(par, invalid.as_slice(), &bad_cus, &types)).is_err());
    println!("GDB first names and CU order checked");
}
