//! Inspect only the parser's input records, before file lookup or linking.
use std::io::{self, BufRead};
use std::ops::ControlFlow;

fn main() {
    bald_par::Par::enter(|par| {
        for line in io::stdin().lock().lines().map(Result::unwrap) {
            let mut fields = line.split('\t');
            let program = fields.next().unwrap();
            let diagnostics = bald_args_diagnostics::Diagnostics::default();
            diagnostics.retain_warnings();
            let parsed =
                bald_args::parse_with_diagnostics_and_program(par, &diagnostics, fields, Some(program.as_ref()));
            let warnings = diagnostics.take_retained_warnings();
            for warning in &warnings {
                assert_eq!(warning, "missing --end-group; added as last command line option", "{line}");
            }
            let args = match parsed {
                Ok(ControlFlow::Continue(args)) => args,
                Ok(ControlFlow::Break(_)) => panic!("unexpected information request: {line}"),
                Err(e) => {
                    assert!(warnings.is_empty(), "{line}");
                    println!("error {}", e.to_string().lines().next().unwrap());
                    continue;
                }
            };
            print!(
                "{} {} {} {}",
                args.common.allow_multiple_def,
                args.elf.linking.static_mode,
                args.elf.linking.late_static,
                warnings.len()
            );
            for input in &args.common.inputs {
                print!(" {}:{}:{}", input.group, input.lazy, input.link_static);
            }
            println!();
        }
    });
}
