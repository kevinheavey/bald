//! Complete partial-link global transformation; parse/setup/checks untimed.
use bald_wasm_binary::binary::Reader;
use bald_wasm_const_expr::global::{GlobalRef, read};
use bald_wasm_object::object::relocations::{Representation, Wide};
use bald_wasm_object::object::{Chunk, Import, Object, Reloc, Symbol};
use bald_wasm_partial_patch::Patcher;
use bald_wasm_partial_types::Resolution;
use bald_wasm_values::values::{IndexedValues, ResolutionCache};
use hashbrown::HashMap;
use std::{hint::black_box, time::Instant};

pub fn run() {
    let args: Vec<_> = std::env::args().filter(|arg| arg != "--bench").collect();
    let case = args.get(1).map(String::as_str).unwrap_or("missing-4096");
    let iterations: usize = args.get(2).map(|s| s.parse().unwrap()).unwrap_or(10);
    let (shape, count) = case.split_once('-').unwrap();
    let count: usize = count.parse().unwrap();
    let mut body = Vec::new();
    if count == 0 {
        body.extend_from_slice(&[0x41, 0]);
    }
    for i in 0..count {
        body.extend_from_slice(&[0x23, 0x80, 0x80, 0x80, 0x80, 0]);
        if i != 0 {
            body.push(0x6a);
        }
    }
    body.push(0x0b);
    let mut reader = Reader { bytes: &body, pos: 0 };
    let mut references = read(&mut reader).unwrap();
    assert_eq!(reader.pos, body.len());
    assert_eq!(references.len(), count);
    let offsets: Vec<_> = references.iter().map(|r| r.start).collect();
    let mut explicit: Vec<_> = references
        .iter()
        .enumerate()
        .filter(|(i, _)| match shape {
            "all" | "ordinary" | "relreverse" => true,
            "mixed" => i.is_multiple_of(2),
            _ => false,
        })
        .map(|(_, r)| Reloc { kind: 7, offset: r.start, index: 0, addend: 0 })
        .collect();
    if shape == "reverse" {
        references.reverse();
    } else if shape == "relreverse" {
        explicit.reverse();
    } else if shape == "duplicates" {
        references = references
            .into_iter()
            .flat_map(|r| [GlobalRef { start: r.start, end: r.end, kind: r.kind, index: r.index }, r])
            .collect();
    }
    let explicit_count = explicit.len();
    let mut chunk = Chunk::new(&body, 0);
    chunk.relocs = 0..explicit_count;
    let mut object = Object {
        name: "initializer.o".into(),
        symbols: vec![Symbol { kind: 2, flags: 0x10, index: 0, offset: 0, size: 0, alignment: 0, name: "target" }],
        globals: vec![Import { module: "env", name: "target", ty: 0x7f }],
        global_types: vec![0x7f],
        defined_globals: vec![chunk],
        global_refs: vec![references],
        relocations: Wide::finish(explicit),
        ..Object::default()
    };
    if shape == "ordinary" {
        object.code = std::mem::take(&mut object.defined_globals);
    }
    let objects = vec![object];
    let mut resolution = Resolution { canonical: Default::default(), cache: ResolutionCache::new([1]) };
    resolution.canonical.entry("target").or_insert((0, 0));
    let ids = IndexedValues::from_entries([1], [((0, 0), 7)]);
    let values = IndexedValues::from_entries([1], [((0, 0), 123)]);
    let selected = bald_wasm_object::numbering::Selected::new(&objects, &[true]).unwrap();
    let numbering = selected.intern(|_, _| {}).unwrap();
    let got = HashMap::new();
    let code = HashMap::new();
    let addresses = IndexedValues::new([0]);
    let segments = IndexedValues::new([0]);
    let sections = HashMap::new();
    let patcher = Patcher {
        table_slots: &bald_wasm_partial_types::table::FunctionSlots::new(&[9, 128, 4096], 9, false).unwrap(),
        code_starts: &HashMap::new(),
        replan: None,
        inputs: numbering.view(),
        resolution: &resolution,
        symbol_ids: &ids,
        got: &got,
        values: &values,
        code_locations: &code,
        segment_addresses: &addresses,
        segment_offsets: &segments,
        section_offsets: &sections,
    };
    let global = shape != "ordinary";
    let run = || {
        let patcher = black_box(&patcher);
        if black_box(global) { patcher.global(0, 0) } else { patcher.code(0, 0) }.unwrap()
    };
    let (output, relocs) = run();
    let mut expected = body.clone();
    for &offset in &offsets {
        expected[offset..offset + 5].copy_from_slice(&[0xfb, 0x80, 0x80, 0x80, 0]);
    }
    assert_eq!(output, expected);
    assert_eq!(relocs.len(), count);
    for (r, &offset) in relocs.iter().zip(&offsets) {
        assert_eq!((r.kind, r.offset, r.index, r.addend), (7, offset, 7, 0));
    }
    let bytes = output.len();
    let fingerprint = output.iter().fold(0u64, |h, &b| h.wrapping_mul(31).wrapping_add(u64::from(b)));
    drop(expected);
    drop(output);
    drop(relocs);
    for _ in 0..3 {
        black_box(run());
    }
    let start = Instant::now();
    for _ in 0..iterations {
        black_box(run());
    }
    println!(
        "{{\"case\":\"{case}\",\"iterations\":{iterations},\"ns\":{},\"bytes\":{bytes},\"fingerprint\":{fingerprint}}}",
        start.elapsed().as_nanos()
    );
}
