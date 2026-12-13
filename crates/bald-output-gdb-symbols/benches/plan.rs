//! Time public symbol planning, with input construction outside the timer.
use bald_output_gdb_cu_vector::CuVector;
use bald_output_gdb_symbols::table::plan;
use std::hint::black_box;
use std::time::Instant;

fn main() {
    let args: Vec<_> = std::env::args().collect();
    let case = &args[1];
    let fields: Vec<_> = case.split('-').collect();
    let threads = fields[0].parse::<usize>().unwrap();
    let count = fields[1].parse::<usize>().unwrap();
    let shape = fields[2];
    let iterations = args[2].parse::<usize>().unwrap();
    let names: Vec<_> = (0..count).map(|i| format!("symbol_{i:08}")).collect();
    let symbols: Vec<_> = names
        .iter()
        .enumerate()
        .map(|(i, name)| {
            let mut vector = CuVector::default();
            let key = match shape {
                "same" => 0,
                "shared" | "long" => i % 257,
                _ => i,
            };
            let len = if shape.starts_with("long") { 64 } else { 2 };
            for j in 0..len {
                vector.push(((key * 71 + j) as u32) | ((j as u32 % 4) << 28));
            }
            (name.as_bytes(), vector)
        })
        .collect();
    let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
    bald_test_support_par::install(&pool, |par| {
        let p = plan(par, symbols).unwrap();
        let mut table = vec![0; p.table_size() * 8];
        let mut bytes = vec![0; p.pool_size()];
        p.write(par, &mut table, &mut bytes);
        let mut symbols = p.into_symbols();
        let fingerprint = table.iter().chain(&bytes).fold(0u64, |h, &v| h.wrapping_mul(31).wrapping_add(u64::from(v)));
        for _ in 0..3 {
            symbols = black_box(plan(par, black_box(symbols)).unwrap()).into_symbols();
        }
        let start = Instant::now();
        for _ in 0..iterations {
            symbols = black_box(plan(par, black_box(symbols)).unwrap()).into_symbols();
        }
        println!("case={case} iterations={iterations} fingerprint={fingerprint} ns={}", start.elapsed().as_nanos());
    });
}
