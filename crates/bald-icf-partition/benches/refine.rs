//! ICF refinement on families of wrappers. Generate and check the graph untimed.
use bald_icf_partition::refine_ordered;
use std::{hint::black_box, time::Instant};

fn main() {
    let args: Vec<_> = std::env::args().filter(|a| a != "--bench").collect();
    let fields: Vec<_> = args[1].split('-').collect();
    let threads: usize = fields[0].parse().unwrap();
    let width: usize = fields[1].parse().unwrap();
    let depth: usize = fields[2].parse().unwrap();
    let shape = fields[3];
    let iterations: usize = args[2].parse().unwrap();
    let n = width * depth;
    let mut initial = Vec::new();
    let mut expected = Vec::new();
    let mut targets = Vec::new();
    for i in 0..n {
        let row = i / width * width;
        let column = i % width;
        let (first, target) = match shape {
            "twins" => (row, usize::from(column == 1)),
            "shared" => (row, column % 32),
            "distinct" => (row, column),
            "pairs" => (i & !1, column),
            "mixed" => (row, if column.is_multiple_of(8) { column } else { column % 32 }),
            "stable" => (row, 0),
            _ => panic!("unknown shape"),
        };
        initial.push(first as u32);
        targets.push(row + width + target);
        expected.push((row + target) as u32);
    }
    // Distinct leaves. Each split travels one layer toward the roots.
    initial.extend(n as u32..(n + width) as u32);
    expected.extend(n as u32..(n + width) as u32);
    targets.extend(n..n + width);
    let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
    bald_test_support_par::install(&pool, |par| {
        let run = |classes| {
            refine_ordered(
                par,
                classes,
                |i| std::iter::once(targets[i]),
                |i, classes| u64::from(classes[i]) << 32 | u64::from(classes[targets[i]]),
                |a, b, classes| classes[targets[a]] == classes[targets[b]],
            )
        };
        assert_eq!(run(initial.clone()), expected);
        let mut elapsed = 0;
        for _ in 0..iterations {
            let classes = initial.clone();
            let start = Instant::now();
            let output = run(black_box(classes));
            elapsed += start.elapsed().as_nanos();
            assert_eq!(output, expected);
        }
        let fingerprint = expected.iter().fold(0u64, |h, &id| h.wrapping_mul(31).wrapping_add(id.into()));
        println!("{{\"ns\":{elapsed},\"fingerprint\":{fingerprint}}}");
    });
}
