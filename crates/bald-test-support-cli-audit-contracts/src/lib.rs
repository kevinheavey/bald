//! The CLI audit's contracts shared by every driver. Each runs in its own
//! directory, so tasks run in parallel; the format-specific ones live in
//! `bald-test-support-cli-audit-modes`.

pub mod compatibility;
pub mod links;
pub mod operands;
pub mod ownership;
pub mod paths;
pub mod reproduction;
pub mod streams;
pub mod warnings;

/// The image magic of the driver's output format.
pub fn magic(driver: &str) -> &'static [u8] {
    match driver {
        "coff" | "mingw" | "mingw-gnu" => b"MZ",
        "wasm" => b"\0asm",
        "macho" => b"\xcf\xfa\xed\xfe",
        _ => b"\x7fELF",
    }
}
