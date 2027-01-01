use bald_validate_compression::{codec as published, prepare};
use bald_validate_elf::{Elf, ReadError, Rela, Section};
use bald_validate_invocation::{Driver, Invocation};

fn options(driver: Driver, unchecked: Vec<String>) -> Invocation {
    // Obtain the real command from the original argument parser. The
    // checker takes its ELF views and input sizes separately.
    use std::ffi::OsString;
    use std::path::Path;
    let mut argv = vec![OsString::from(if driver == Driver::Gnu { "ld.bfd" } else { "ld.lld" })];
    argv.extend(unchecked.iter().map(OsString::from));
    argv.push("member.o".into());
    let command = bald_validate_invocation::inventory_with(Path::new("/fixture"), &argv, |path| {
        assert_eq!(path, Path::new("/fixture/member.o"));
        Ok(b"\x7fELF".to_vec())
    })
    .unwrap();
    assert_eq!(command.driver, driver);
    assert_eq!(command.unchecked, unchecked);
    command
}
