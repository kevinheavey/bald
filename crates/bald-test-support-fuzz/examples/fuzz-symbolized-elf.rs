//! Compare symbolized Elf probe tables in each supported link mode.
mod probe_cli;
mod probe_shared;
use probe_shared::{Format, campaign};

const MODES: &[(&str, &str)] = &[
    ("gnu", ""),
    ("lld", ""),
    ("gnu", "--gc-sections KEEP"),
    ("lld", "--gc-sections KEEP"),
    ("gnu", "RTHEN"),
    ("lld", "RTHEN"),
    ("gnu", "--gc-sections KEEP RTHEN"),
    ("gnu", "ARCH KEEP"),
    ("lld", "ARCH KEEP"),
    ("gnu", "ARCH"),
    ("lld", "ARCH"),
    ("gnu", "--start-group ARCH --end-group"),
    ("lld", "--icf=all --gc-sections KEEP"),
    ("gnu", "--sort-section=name"),
    ("lld", "--sort-section=name"),
    ("gnu", "--sort-section=alignment"),
    ("gnu", "-z separate-code --no-relax"),
    ("lld", "-z separate-code"),
    ("gnu", "-no-pie -z noseparate-code"),
    ("gnu", "-pie"),
    ("gnu", "-pie --gc-sections KEEP"),
    ("lld", "-pie -z notext --apply-dynamic-relocs"),
    ("lld", "-pie -z notext --apply-dynamic-relocs --gc-sections KEEP"),
];

fn main() -> anyhow::Result<std::process::ExitCode> {
    campaign(Format::Elf, MODES)
}
