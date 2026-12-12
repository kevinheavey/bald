//! Compare symbolized Macho probe tables in each supported link mode.
mod probe_cli;
mod probe_shared;
use probe_shared::{Format, campaign};

const MODES: &[(&str, &str)] = &[
    ("lld", ""),
    ("lld", "-dead_strip"),
    ("lld", "--icf=all"),
    ("lld", "-order_file order.txt"),
    ("lld", "-no_deduplicate"),
    ("lld", "-dead_strip --icf=all"),
    ("lld", "LIB"),
    ("lld", "-all_load LIB"),
    ("lld", "-ObjC LIB"),
];

fn main() -> anyhow::Result<std::process::ExitCode> {
    campaign(Format::Macho, MODES)
}
