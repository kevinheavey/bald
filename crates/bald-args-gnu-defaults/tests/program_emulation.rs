//! A cross `ld`'s default emulation follows binutils' configure.tgt: Linux
//! triples take the Linux emulation, `*-elf` and `*-eabi*` the bare-metal one.
use bald_args_gnu_defaults::{driver_emulation, program_emulation};
use std::ffi::OsStr;

#[test]
fn the_operating_system_picks_bare_metal_or_linux() {
    for (program, emulation) in [
        ("arm-none-eabi-ld", "armelf"),
        ("arm-eabi-ld", "armelf"),
        ("arm-none-linux-gnueabihf-ld", "armelf_linux_eabi"),
        ("arm-linux-gnueabihf-ld", "armelf_linux_eabi"),
        ("aarch64-none-elf-ld", "aarch64elf"),
        ("aarch64-elf-ld", "aarch64elf"),
        ("aarch64-none-linux-gnu-ld", "aarch64linux"),
        ("aarch64-linux-gnu-ld", "aarch64linux"),
        ("aarch64_be-none-elf-ld", "aarch64elfb"),
    ] {
        assert_eq!(program_emulation(Some(OsStr::new(program))).as_deref(), Some(emulation), "{program}");
    }
}

#[test]
fn a_bare_metal_driver_names_its_emulation() {
    for (driver, emulation) in [
        ("/opt/arm/bin/arm-none-eabi-gcc", Some("armelf")),
        ("arm-none-eabi-g++", Some("armelf")),
        ("arm-none-eabi-gcc-13.2.1", Some("armelf")),
        ("arm-linux-gnueabihf-gcc", None),
        ("arm-none-linux-gnueabihf-gcc", None),
        ("gcc", None),
    ] {
        assert_eq!(driver_emulation(OsStr::new(driver)).as_deref(), emulation, "{driver}");
    }
}
