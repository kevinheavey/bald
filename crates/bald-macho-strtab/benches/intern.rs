//! Full string-table batches; input names and hashes are prepared outside timing.
use bald_macho_strtab::StringTable;
use std::{hint::black_box, time::Instant};

type Batch = fn(&str, &[(Vec<u8>, u64)]) -> (Vec<u8>, u64);

fn batch<const RECORD: bool>(case: &str, inputs: &[(Vec<u8>, u64)]) -> (Vec<u8>, u64) {
    let mut table = StringTable::default();
    if !case.ends_with("growth") {
        table.reserve_names(inputs.len());
    }
    let mut offsets = 0u64;
    if case.starts_with("deferred") {
        let mut pending = table.defer();
        for (name, hash) in inputs {
            offsets = offsets.wrapping_add(pending.intern::<RECORD>(name, *hash).unwrap() as u64);
        }
        table = bald_test_support_par::par(|par| pending.commit(par));
    } else {
        for (name, hash) in inputs {
            offsets = offsets.wrapping_add(table.intern_hashed(name, *hash).unwrap() as u64);
        }
    }
    (table.into_bytes(), offsets)
}

fn main() {
    let args: Vec<_> = std::env::args().filter(|a| a != "--bench").collect();
    let case = args.get(1).map(String::as_str).unwrap_or("direct_unique");
    let iterations: usize = args.get(2).map(|s| s.parse().unwrap()).unwrap_or(10);
    let n = if case.ends_with("collision") {
        256
    } else if case.ends_with("single") {
        1
    } else if case.ends_with("small") {
        16
    } else {
        65536
    };
    let inputs: Vec<_> = (0..n)
        .map(|i| {
            let id = if case.ends_with("repeat") {
                i % 64
            } else if case.ends_with("mixed") {
                i / 4
            } else {
                i
            };
            let name = format!("_ZN12SymbolModule21function_with_context17h{id:016x}E").into_bytes();
            let hash = if case.ends_with("collision") { 7 } else { bald_name_table::hash_bytes(&name) };
            (name, hash)
        })
        .collect();
    let batch: Batch = if case == "deferred_unrecorded" { batch::<false> } else { batch::<true> };
    let (bytes, offsets) = batch(case, &inputs);
    let fingerprint = bytes.iter().fold(offsets, |h, &b| h.wrapping_mul(0x100000001b3).wrapping_add(u64::from(b)));
    let length = bytes.len();
    drop(bytes);
    let start = Instant::now();
    for _ in 0..iterations {
        black_box(batch(black_box(case), black_box(&inputs)));
    }
    println!(
        "{{\"ns\":{},\"fingerprint\":{fingerprint},\"length\":{length},\"names\":{n}}}",
        start.elapsed().as_nanos()
    );
}
