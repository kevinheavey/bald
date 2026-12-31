//! An edited object imports thousands of new functions in an image with DWARF debug information, whose symbol table names
//! each. The patch looked for each name in all symbols of the edited object, and for each new entry in all old ones.
use crate::support::{assemble, coff_imports};
use bald_test_support_base::bald_executable;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_host_tools::skip_unless;
use bald_test_support_pe::pe::{P, tools};
use std::fmt::Write as _;
use std::process::Command;

const COUNT: usize = 3_000;

#[test]
fn an_object_gains_and_loses_thousands_of_imports() {
    skip_unless!(tools());
    let t = P::new();
    let exports: Vec<String> = (0..COUNT).map(|index| format!("imported{index}")).collect();
    let Some(library) = t.import_lib("provider", &exports.iter().map(String::as_str).collect::<Vec<_>>()) else {
        return;
    };
    let link = |fresh: bool| {
        let name = if fresh { "fresh" } else { "warm" };
        Command::new(bald_executable())
            .args(["--no-fork", "--stats", "/debug:dwarf"])
            .args(crate::support::RETAIN_INPUTS)
            .arg(format!("/out:{}", t.path(&format!("{name}.exe")).display()))
            .args([t.path("start.obj"), t.path("edited.obj"), library.clone()])
            .env("BALD_CACHE", if fresh { "0".into() } else { t.path("cache").into_os_string() })
            .checked_output();
    };
    let start = ".text\n.globl entry\nentry: call edited\ncall imported0\nret\n";
    assemble(&t, "start", start);
    for (edit, step) in [COUNT, 1, 2, 1, COUNT].into_iter().enumerate() {
        let mut source = String::from(".text\n.globl edited\nedited:\n");
        for index in (0..COUNT).step_by(step) {
            writeln!(source, "call imported{index}").unwrap();
        }
        assemble(&t, "edited", &(source + "ret\n"));
        link(false);
        link(true);
        let [patched, fresh] = coff_imports(&t, |report| {
            let names = report.lines().filter_map(|line| line.trim().strip_prefix("Symbol: "));
            names.map(|name| name.split(' ').next().unwrap().to_owned()).collect::<std::collections::BTreeSet<_>>()
        });
        assert!(patched.is_superset(&fresh) && fresh.len() == COUNT.div_ceil(step), "edit {edit}");
    }
}
