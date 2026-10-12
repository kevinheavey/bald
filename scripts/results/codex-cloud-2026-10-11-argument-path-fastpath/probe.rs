//! Diagnostic phase timings using unchanged release libraries and Bald's allocator.
use std::hint::black_box;
use std::time::Instant;

#[global_allocator]
static GLOBAL: bald_bumpalloc::Bump = bald_bumpalloc::Bump;

fn main() {
    bald_bumpalloc::configure_one_shot_process();
    let start = Instant::now();
    let arguments = bald_response::Arguments::load().unwrap();
    let load = start.elapsed().as_nanos();
    let start = Instant::now();
    let program = arguments.program();
    let copy = start.elapsed().as_nanos();
    black_box(&program);
    let start = Instant::now();
    let argv: Vec<&str> = arguments.iter().collect();
    let collect = start.elapsed().as_nanos();
    let start = Instant::now();
    let parsed = bald_args::parse_with_diagnostics_and_program(&bald_args_diagnostics::Diagnostics::default(), argv.iter().copied(), program).unwrap();
    let parse = start.elapsed().as_nanos();
    assert!(matches!(parsed, std::ops::ControlFlow::Continue(_)));
    black_box(&parsed);
    drop(parsed);
    let mut loads = 0;
    let mut copies = 0;
    let mut parses = 0;
    let mut drops = 0;
    const N: usize = 64;
    for _ in 0..N {
        let start = Instant::now();
        let loaded = bald_response::Arguments::load().unwrap();
        loads += start.elapsed().as_nanos();
        black_box(&loaded);
        drop(loaded);
        let start = Instant::now();
        let copied = arguments.program();
        copies += start.elapsed().as_nanos();
        black_box(&copied);
        let _ = copied;
        let start = Instant::now();
        let parsed = bald_args::parse_with_diagnostics_and_program(&bald_args_diagnostics::Diagnostics::default(), black_box(argv.iter().copied()), program).unwrap();
        parses += start.elapsed().as_nanos();
        black_box(&parsed);
        let start = Instant::now();
        drop(parsed);
        drops += start.elapsed().as_nanos();
    }
    println!("{{\"expanded_argc\":{},\"cold_load_ns\":{load},\"cold_copy_ns\":{copy},\"cold_collect_ns\":{collect},\"cold_parse_ns\":{parse},\"warm_iterations\":{N},\"warm_load_ns\":{},\"warm_copy_ns\":{},\"warm_parse_ns\":{},\"warm_parse_drop_ns\":{}}}", argv.len(), loads / N as u128, copies / N as u128, parses / N as u128, drops / N as u128);
}
