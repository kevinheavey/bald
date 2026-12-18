mod support;
use bald_pdb_model::{info_stream, injected::add};
use bald_test_support_alloc::Requests;
use rustc_hash::FxHashMap;

#[global_allocator]
static ALLOCATOR: Requests<false> = Requests::new();

fn main() {
    let args: Vec<_> = std::env::args().filter(|arg| arg != "--bench").collect();
    let (count, shape) = args[1].split_once('-').unwrap();
    if count == "virtual" {
        virtual_name(shape);
        return;
    }
    if count == "injected" {
        injected(shape.parse().unwrap());
        return;
    }
    let count: usize = count.parse().unwrap();
    let named: Vec<_> = (0..count)
        .map(|i| {
            let name = match shape {
                "empty" => String::new(),
                "long" => format!("{}name_{i:08x}", "directory/".repeat(25)),
                _ => format!("n{i:08x}"),
            };
            (name, (i + 7) as u32)
        })
        .collect();
    let (output, counts) = ALLOCATOR.count(|| info_stream([0x5a; 16], &named).unwrap());
    let fingerprint = output.iter().fold(0u64, |h, &b| h.wrapping_mul(31).wrapping_add(u64::from(b)));
    println!(
        "{{\"case\":\"{}\",\"allocations\":{},\"reallocations\":{},\"requested\":{},\"size\":{},\"capacity\":{},\"fingerprint\":{fingerprint}}}",
        args[1],
        counts.allocations,
        counts.reallocations,
        counts.bytes,
        output.len(),
        output.capacity()
    );
}

fn injected(count: usize) {
    let sources: Vec<_> = (0..count).map(|i| (format!("view_{i}.natvis"), vec![i as u8; 32])).collect();
    let names: FxHashMap<_, _> = sources.iter().enumerate().map(|(i, (name, _))| (name.as_str(), i as u32)).collect();
    let mut streams = vec![Vec::new(); 7];
    let (named, counts) = ALLOCATOR.count(|| add(&sources, &names, &mut streams).unwrap());
    let size: usize = streams.iter().map(Vec::len).sum();
    let capacity: usize = streams.iter().map(Vec::capacity).sum();
    let mut fingerprint = streams.iter().flatten().fold(0u64, |h, &b| h.wrapping_mul(31).wrapping_add(u64::from(b)));
    for (name, index) in named {
        for b in name.bytes().chain(index.to_le_bytes()) {
            fingerprint = fingerprint.wrapping_mul(31).wrapping_add(u64::from(b));
        }
    }
    println!(
        "{{\"case\":\"injected-{count}\",\"allocations\":{},\"reallocations\":{},\"requested\":{},\"size\":{size},\"capacity\":{capacity},\"fingerprint\":{fingerprint}}}",
        counts.allocations, counts.reallocations, counts.bytes
    );
}

fn virtual_name(case: &str) {
    let input = support::virtual_input(case);
    let (output, counts) = ALLOCATOR.count(|| bald_pdb_model::injected::virtual_name(&input));
    let fingerprint = output.bytes().fold(0u64, |h, b| h.wrapping_mul(31).wrapping_add(u64::from(b)));
    println!(
        "{{\"case\":\"virtual-{case}\",\"allocations\":{},\"reallocations\":{},\"requested\":{},\"size\":{},\"capacity\":{},\"fingerprint\":{fingerprint}}}",
        counts.allocations,
        counts.reallocations,
        counts.bytes,
        output.len(),
        output.capacity()
    );
}
