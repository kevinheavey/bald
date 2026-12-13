#![forbid(unsafe_code)]
use bald_validate_elf::ReadError;
use std::process::ExitCode;
fn main() -> ExitCode {
    let mut args = std::env::args_os().skip(1).peekable();
    let arm = args.next_if(|s| s == "--arm").is_some();
    let Ok(files) = args.map(std::fs::read).collect::<Result<Vec<_>, _>>() else {
        eprintln!("cannot read ELF files");
        return ExitCode::from(2);
    };
    let [image, objects @ ..] = files.as_slice() else {
        eprintln!("usage: validate-elf32 [--arm] IMAGE OBJECT...");
        return ExitCode::from(2);
    };
    let inputs = objects.iter().map(Vec::as_slice).collect::<Vec<_>>();
    let validate = if arm { bald_validate_elf32::validate_arm } else { bald_validate_elf32::validate_i386 };
    match validate(&inputs, image) {
        Ok(r) => {
            println!("verified ELF32: {} contributions, {} fields, {} bytes", r.sections, r.fields, r.bytes);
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
