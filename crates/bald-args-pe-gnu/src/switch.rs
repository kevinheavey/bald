//! Decisions between recognizing a switch and consuming its operands.
use bald_driver_options::{Driver, Matched};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Action {
    LateFlavor,
    RemovedPersonality,
    JoinNext,
    Unknown,
    ObsoleteY,
    UndocumentedI,
    IgnoreO,
    Summary,
    Accepted { option: Matched, ignore_in_relink: bool, probe_gnu: bool },
}

/// The two program-name aliases can turn a bare option into a retry
/// before validation. Driver-specific exceptions require a valid switch.
#[inline]
pub fn inspect(driver: Driver, arg: &str, gold_or_mold: bool, syntax: bool) -> Action {
    if matches!(arg, "--flavor" | "-flavor") {
        return Action::LateFlavor;
    }
    if arg == "--personality" || arg.starts_with("--personality=") {
        return Action::RemovedPersonality;
    }
    if gold_or_mold && matches!(arg, "--icf" | "--spare-program-headers") {
        return Action::JoinNext;
    }
    validated(driver, arg, syntax)
}

fn validated(driver: Driver, arg: &str, syntax: bool) -> Action {
    let Some(option) = bald_driver_options::validate(driver, arg) else { return Action::Unknown };
    // ld64 -ySYMBOL and MinGW -OLEVEL use joined operands. A bare
    // spelling leaves the following word available to the driver.
    match driver {
        Driver::Macho if arg == "-y" => return Action::ObsoleteY,
        Driver::Macho if arg == "-i" => return Action::UndocumentedI,
        Driver::Mingw if arg == "-O" => return Action::IgnoreO,
        Driver::Coff if arg.strip_prefix(['/', '-']).is_some_and(|s| s.eq_ignore_ascii_case("summary")) => {
            return Action::Summary;
        }
        Driver::Native
        | Driver::Gnu
        | Driver::Ld
        | Driver::GnuPe
        | Driver::Elf
        | Driver::Macho
        | Driver::Coff
        | Driver::Mingw => {}
    }
    let probe_gnu = !syntax && !matches!(driver, Driver::Macho | Driver::Coff);
    Action::Accepted { option, ignore_in_relink: ignore_in_relink(arg), probe_gnu }
}

fn ignore_in_relink(arg: &str) -> bool {
    matches!(arg, "--stats" | "-stats" | "-print_statistics" | "--no-fork")
        || arg.starts_with("-plugin-opt=-fresolution=")
}
