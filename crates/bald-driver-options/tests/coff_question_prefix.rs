#![cfg(kani)]

use bald_driver_options::{Driver, normalize_coff};

// The policy decides whether formatting a canonical slash spelling is allowed.
// The link survey checks the rendered spelling through the real parser.
pub fn normalized_spelling(_: std::fmt::Arguments<'_>) -> String {
    String::new()
}

#[kani::proof]
#[kani::stub(std::fmt::format, normalized_spelling)]
#[kani::unwind(16)]
fn only_the_coff_grammars_normalize_question_prefixes() {
    let drivers = [
        Driver::Native,
        Driver::Coff,
        Driver::Gnu,
        Driver::GnuPe,
        Driver::Mingw,
        Driver::Ld,
        Driver::Elf,
        Driver::Macho,
    ];
    let driver = drivers[usize::from(kani::any::<u8>() % 8)];
    let dash: bool = kani::any();
    let known: bool = kani::any();
    let actual = match (dash, known) {
        (false, true) => normalize_coff(driver, "/?VeRsIoN:1.2"),
        (true, true) => normalize_coff(driver, "-?VeRsIoN:1.2"),
        (false, false) => normalize_coff(driver, "/?é.obj"),
        (true, false) => normalize_coff(driver, "-?é.obj"),
    };
    let should_normalize = driver == Driver::Coff || (driver == Driver::Native && known);
    assert!(actual.is_some() == should_normalize);
    kani::cover!(driver == Driver::Native && known && dash);
    kani::cover!(driver == Driver::Native && !known && !dash);
}
