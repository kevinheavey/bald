use bald_args_types::Args;
use std::ops::ControlFlow;

pub fn parsed<'a>(program: &str, argv: &[&'a str]) -> Result<Args<'a>, String> {
    match crate::support::driver(program, argv.iter().copied()) {
        Ok(ControlFlow::Continue(args)) => Ok(args),
        Ok(ControlFlow::Break(_)) => panic!("unexpected print request"),
        Err(error) => Err(error.to_string()),
    }
}
