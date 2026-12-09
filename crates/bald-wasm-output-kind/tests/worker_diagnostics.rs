#![cfg(kani)]
use bald_wasm_output_kind::link::{Errors, LinkOptions};
use bald_wasm_output_kind::{Flag, Requests, limit_errors, table};

// Any mismatched byte can serve as the witness for an out-of-order diagnostic.
fn same_text(actual: &str, expected: &str) {
    assert_eq!(actual.len(), expected.len());
    let at: usize = kani::any();
    if at < expected.len() {
        assert_eq!(actual.as_bytes()[at], expected.as_bytes()[at]);
    }
}

#[kani::proof]
#[kani::unwind(18)]
fn worker_errors_follow_debug_compression_and_precede_relocatable_errors() {
    let compress: bool = kani::any();
    let named_entry: bool = kani::any();
    let collect: bool = kani::any();
    let bad_partitions: bool = kani::any();
    let bad_jobs: bool = kani::any();
    let limit: usize = kani::any();

    let opts = LinkOptions { compress, entry: named_entry.then_some("f"), gc: Some(collect), ..Default::default() };
    let mut output = Requests::default();
    output.apply(Flag::Relocatable);
    let errors = opts.validate(output, table::Configured::Ready(table::Policy::default())).err();
    let workers = bad_partitions.then_some("partitions").into_iter().chain(bad_jobs.then_some("jobs"));
    let merged = Errors::with_workers(errors, workers);
    // Walk the production merge once. Materializing its bounded result keeps CBMC
    // from re-expanding all thirteen output rules at each error-budget step.
    let mut messages = [""; 6];
    let mut count = 0;
    merged.for_each(|message| {
        messages[count] = message;
        count += 1;
    });
    let rank = usize::from(kani::any::<u8>());
    kani::assume(rank <= messages.len());
    let actual = limit_errors(messages[..count].iter().copied(), limit).nth(rank);
    let expected = [
        compress.then_some(
            "--compress-relocations is incompatible with output debug information. Please pass --strip-debug or --strip-all",
        ),
        bad_partitions.then_some("partitions"),
        bad_jobs.then_some("jobs"),
        named_entry.then_some("entry point specified for relocatable output file"),
        collect.then_some("-r and --gc-sections may not be used together"),
        compress.then_some("-r -and --compress-relocations may not be used together"),
    ];
    let mut total = 0;
    let mut selected = None;
    for candidate in expected {
        if candidate.is_some() {
            if total == rank {
                selected = candidate;
            }
            total += 1;
        }
    }
    assert_eq!(count, total);
    if limit != 0 && limit < total && rank >= limit {
        selected =
            (rank == limit).then_some("too many errors emitted, stopping now (use -error-limit=0 to see all errors)");
    }
    match (actual, selected) {
        (Some(observed), Some(message)) => same_text(observed, message),
        (None, None) => {}
        _ => panic!("unexpected diagnostic count"),
    }
}
