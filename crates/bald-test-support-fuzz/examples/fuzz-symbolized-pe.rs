//! Compare symbolized Pe probe tables in each supported link mode.
mod probe_cli;
mod probe_shared;
use probe_shared::{Format, campaign};

const MODES: &[(&str, &str)] = &[
    ("lld", ""),
    ("lld", "/opt:ref"),
    ("lld", "/opt:icf"),
    ("lld", "/opt:noref /opt:noicf"),
    ("lld", "/fixed"),
    ("lld", "/dynamicbase:no"),
    ("lld", "/merge:.rdata=.data"),
    ("lld", "/order:@order.txt"),
    ("lld", "/lldmingw"),
    ("lld", "LIB"),
    ("lld", "/opt:ref /include:probe1 LIB"),
];

fn main() -> anyhow::Result<std::process::ExitCode> {
    campaign(Format::Pe, MODES)
}
