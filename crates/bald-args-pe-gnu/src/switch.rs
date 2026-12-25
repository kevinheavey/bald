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

/// Note the words among those `bald_args_plain` read into `args` that a relink
/// ignores: `--stats`, and `-plugin-opt=-fresolution=FILE`, where GCC names a new
/// temporary file in every link. That reader does not tell an option from
/// another's value, so if some such word may be a value, none is left out of
/// the relink's identity.
pub fn note_ignored<'arg>(
    read: &[&'arg str],
    stats: bool,
    args: &bald_args_elf::LinkingArgs,
    ignored: &mut bald_args_common::IgnoredArgs<'arg>,
) {
    if stats {
        let mut words = read.iter().filter(|&&word| word == "--stats");
        if let (Some(word), None) = (words.next(), words.next()) {
            ignored.push(word);
        }
    }
    const WORD: &str = "-plugin-opt=-fresolution=";
    let option = &WORD["-plugin-opt=".len()..];
    let named = read.iter().filter(|word| word.starts_with(WORD));
    let options = args.plugins.iter().flat_map(|(_, options)| options).chain(&args.plugin_opts);
    if named.clone().count() == options.filter(|read| read.starts_with(option)).count() {
        named.for_each(|word| ignored.push(word));
    }
}

/// Which extra names and emulation to use when resolving this word.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PrefixSearch {
    Skip,
    Emulation,
    Pe,
}

/// Grammar in effect after the earlier option handlers have run.
#[derive(Clone, Copy)]
pub struct Spellings {
    pub lld: bool,
    pub ld64: bool,
    pub pe: bool,
    pub cross_driver: bool,
}

impl Spellings {
    /// Inspect the original spelling. PE permits two dashes and includes its
    /// own vocabulary. ELF preserves joined -L paths and -m emulations.
    pub fn search(self, driver: Driver, arg: &str) -> PrefixSearch {
        if self.lld || self.ld64 {
            return PrefixSearch::Skip;
        }
        let ordinary = (self.pe || !arg.starts_with("--")) && arg.len() > 2;
        if !(ordinary || matches!(driver, Driver::Gnu | Driver::GnuPe) && bald_args_spelling::gnu_prefix_collision(arg))
        {
            return PrefixSearch::Skip;
        }
        if self.pe {
            return PrefixSearch::Pe;
        }
        if arg.starts_with("-L") || bald_args_spelling::scan::joined_emulation(arg).is_some() && !arg.contains('=') {
            return PrefixSearch::Skip;
        }
        PrefixSearch::Emulation
    }

    pub fn clusters(self) -> bool {
        !self.lld && !self.ld64 && !self.cross_driver
    }
}
