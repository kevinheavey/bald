use bald_wasm_output_kind::link::{Errors, LinkOptions};
use bald_wasm_output_kind::{Flag, Requests, limit_errors, table};

#[test]
fn worker_messages_share_the_budget_between_compression_errors() {
    let mut output = Requests::default();
    output.apply(Flag::Relocatable);
    let all = [
        "--compress-relocations is incompatible with output debug information. Please pass --strip-debug or --strip-all",
        "partitions",
        "jobs",
        "entry point specified for relocatable output file",
        "-r and --gc-sections may not be used together",
        "-r -and --compress-relocations may not be used together",
    ];
    for budget in 0..=all.len() + 1 {
        let opts = LinkOptions { compress: true, entry: Some("f"), gc: Some(true), ..Default::default() };
        let errors = opts.validate(output, table::Configured::Ready(table::Policy::default())).err();
        let merged = Errors::with_workers(errors, ["partitions", "jobs"].into_iter());
        let actual = limit_errors(merged, budget).collect::<Vec<_>>();
        let mut expected = all.to_vec();
        if budget != 0 && budget < all.len() {
            expected.truncate(budget);
            expected.push("too many errors emitted, stopping now (use -error-limit=0 to see all errors)");
        }
        assert_eq!(actual, expected);
    }
}
