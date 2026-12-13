#![forbid(unsafe_code)]

use bald_validate_elf::ReadError;
use std::process::ExitCode;

fn main() -> ExitCode {
    let mut args = std::env::args_os().skip(1).peekable();
    let reserved = args.next_if(|s| s == "--reserved").is_some();
    let no_relax = args.next_if(|s| s == "--no-relax").is_some();
    let Ok(files) = args.map(std::fs::read).collect::<Result<Vec<_>, _>>() else {
        eprintln!("cannot read ELF files");
        return ExitCode::from(2);
    };
    let [image, objects @ ..] = files.as_slice() else {
        eprintln!("usage: validate-riscv64 [--reserved] [--no-relax] IMAGE OBJECT...");
        return ExitCode::from(2);
    };
    let inputs = objects.iter().map(Vec::as_slice).collect::<Vec<_>>();
    let verify = if reserved { bald_validate_riscv64::validate_reserved } else { bald_validate_riscv64::validate };
    match verify(&inputs, image, no_relax) {
        Ok(r) => {
            println!(
                "verified RV64: {} contributions, {} fields, {} bytes, {} calls shortened, {} alignments, {} bytes removed",
                r.sections, r.fields, r.bytes, r.calls_shortened, r.alignments, r.removed_bytes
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
