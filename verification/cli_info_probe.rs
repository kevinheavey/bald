//! Observe the parser's return and pending banner before any link runs.
use bald_args_native::information::LinkParse;
use bald_input_format::InputFormat;
use std::io::{self, BufRead};
use std::ops::ControlFlow;

fn main() {
    bald_par::Par::enter(|par| {
        let parse = |program: &str, args: &[&str]| {
            let mut link = LinkParse::from(Some(InputFormat::Elf));
            match bald_args::parse_link(
                par,
                &Default::default(),
                args.iter().copied(),
                Some(program.as_ref()),
                Default::default(),
                &mut link,
                false,
            ) {
                Ok((ControlFlow::Break(text), _)) => Ok(ControlFlow::Break(text)),
                Ok((ControlFlow::Continue(args), _)) => Ok(ControlFlow::Continue(args.common.version_banner)),
                Err(e) => Err(e.to_string().lines().next().unwrap().to_owned()),
            }
        };
        let answers = ["ld.bfd", "ld.lld"].map(|program| {
            let text = |flag| match parse(program, &[flag]).unwrap() {
                ControlFlow::Break(output) => output,
                ControlFlow::Continue(_) => panic!("{program} {flag} did not stop"),
            };
            let help = text("--help");
            let version = text("--version");
            assert_ne!(help, version);
            assert!(!help.is_empty() && !version.is_empty());
            (program, help, version)
        });
        for line in io::stdin().lock().lines().map(Result::unwrap) {
            let mut fields = line.split('\t');
            let program = fields.next().unwrap();
            let (_, help, version) = answers.iter().find(|row| row.0 == program).unwrap();
            let outcome = match parse(program, &fields.collect::<Vec<_>>()) {
                Ok(reply) => reply,
                Err(error) => {
                    println!("{error}");
                    continue;
                }
            };
            let decision = match outcome {
                ControlFlow::Break(text) if text == *help => "help",
                ControlFlow::Break(text) if text == *version => "version",
                ControlFlow::Continue(Some(text)) if text == *version => "banner",
                ControlFlow::Continue(None) => "continue",
                other => panic!("unexpected information reply for {line}: {other:?}"),
            };
            println!("{decision}");
        }
    });
}
