use bald_wasm_incr_reframe::{Bodies, Body, CodeOffset, Fields, Layout, NewOffset, OldBody, OldOffset, Section, Span};
use std::{hint::black_box, time::Instant};

fn main() {
    let args: Vec<_> = std::env::args().filter(|a| a != "--bench").collect();
    let count: usize = args[1].parse().unwrap();
    let shape = &args[2];
    let iterations: usize = args[3].parse().unwrap();
    let sections: Vec<_> = (0..count)
        .map(|i| {
            let start = 64 + i as u64 * 128;
            let new = 96 + i as u64 * 160;
            Section {
                old: Span { start: OldOffset(start), payload: OldOffset(start + 3), end: OldOffset(start + 120) },
                new: Span { start: NewOffset(new), payload: NewOffset(new + 3), end: NewOffset(new + 120) },
                code: shape == "code" && i + 1 == count,
            }
        })
        .collect();
    let mut bodies = Bodies::new();
    if shape == "code" && count > 0 {
        bodies.insert(
            OldBody(sections[count - 1].old.payload.0),
            Body { offset: CodeOffset(32), size: 128, old_span: 117 },
        );
    }
    let layout = Layout { sections, bodies, fields: Fields::new(), code_base: 1 << 20 };
    let queries: Vec<_> = (0..4096)
        .map(|i| {
            let section = if count == 0 {
                0
            } else {
                match shape.as_str() {
                    "first" => 0,
                    "second" => 1.min(count - 1),
                    "early" => 8.min(count - 1),
                    "last" | "code" => count - 1,
                    _ => i * 73 % count,
                }
            };
            if shape == "miss" { 64 + section as u64 * 128 + 124 } else { 64 + section as u64 * 128 + 16 }
        })
        .collect();
    let mut fingerprint = 0u64;
    for &query in &queries {
        let actual = layout.offset(OldOffset(query)).map(|n| n.0);
        fingerprint = fingerprint.wrapping_mul(31).wrapping_add(actual.unwrap_or(u64::MAX));
    }
    let start = Instant::now();
    for _ in 0..iterations {
        for &query in &queries {
            black_box(layout.offset(OldOffset(black_box(query))));
        }
    }
    println!("{{\"ns\":{},\"queries\":{},\"fingerprint\":{fingerprint}}}", start.elapsed().as_nanos(), queries.len());
}
