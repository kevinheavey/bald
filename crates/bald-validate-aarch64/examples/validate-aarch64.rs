//! Validate IMAGE from a complete, ordered direct-object list.
#![forbid(unsafe_code)]

use bald_validate_elf::ReadError;
use std::process::ExitCode;

fn main() -> ExitCode {
    let Ok(files) = std::env::args_os().skip(1).map(std::fs::read).collect::<Result<Vec<_>, _>>() else {
        eprintln!("cannot read ELF files");
        return ExitCode::from(2);
    };
    let [image, objects @ ..] = files.as_slice() else {
        eprintln!("usage: validate-aarch64 IMAGE OBJECT...");
        return ExitCode::from(2);
    };
    let inputs = objects.iter().map(Vec::as_slice).collect::<Vec<_>>();
    match bald_validate_aarch64::validate(&inputs, image) {
        Ok(r) => {
            println!(
                "verified AArch64: {} contributions, {} fields, {} bytes, {} globals",
                r.sections, r.fields, r.bytes, r.globals
            );
            ExitCode::SUCCESS
        }
        Err(ReadError::Malformed(reason)) => {
            eprintln!("contradiction: {reason}");
            ExitCode::FAILURE
        }
        Err(ReadError::Unsupported(reason)) => {
            eprintln!("unsupported: {reason}");
            ExitCode::from(2)
        }
    }
}
