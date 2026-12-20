//! One expanded, tab-separated ELF invocation per line. No input file is opened.
use bald_args_common::InputKind;
use std::io::{self, BufRead};
use std::ops::ControlFlow;

fn main() {
    bald_par::Par::enter(|par| {
        for line in io::stdin().lock().lines().map(Result::unwrap) {
            let mut fields = line.split('\t');
            let program = fields.next().unwrap();
            let outcome = bald_args::parse_with_diagnostics_and_program(
                par,
                &Default::default(),
                std::iter::once("entry.o").chain(fields),
                Some(program.as_ref()),
            );
            let args = match outcome {
                Ok(ControlFlow::Continue(args)) => args,
                Ok(ControlFlow::Break(text)) => panic!("unexpected information request: {text}"),
                Err(e) => {
                    println!("error {}", e.to_string().lines().next().unwrap());
                    continue;
                }
            };
            let (entry, libs) = args.common.inputs.split_first().unwrap();
            assert!(matches!(&entry.kind, InputKind::File(p) if p == "entry.o"));
            print!("{:?} {}", args.elf.output_kind, args.common.output.display());
            print!(" {:?} {} {:?}", args.common.threads, args.elf.diagnostics.error_limit, args.elf.layout.hash_style);
            let link = &args.elf.linking;
            print!(
                " {:?} {} {} {} {:?} {} {} {}",
                link.unresolved,
                link.no_undefined,
                link.allow_shlib_undefined,
                link.report_shlib_undefined,
                link.undef_action,
                link.noinhibit_exec,
                args.common.fatal_warnings,
                args.common.no_warnings
            );
            for lib in libs {
                let InputKind::Lib(name) = &lib.kind else { panic!("unexpected input: {line}") };
                print!(
                    " {name}:{}{}{}{}",
                    u8::from(lib.link_static),
                    u8::from(lib.whole_archive),
                    u8::from(lib.as_needed),
                    u8::from(lib.copy_needed)
                );
            }
            println!();
        }
    });
}
