//! Validate IMAGE from a complete, ordered direct-object list.
#![forbid(unsafe_code)]

use bald_validate_elf::ReadError;
use std::process::ExitCode;

fn main() -> ExitCode {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let reserved = args.first().is_some_and(|s| s == "--reserved");
    let no_relax = args.first().is_some_and(|s| s == "--no-relax");
    let mut starts = Vec::new();
    for arg in &args {
        let Some(request) = arg.to_str().and_then(|s| s.strip_prefix("--section-start=")) else { break };
        let Some((name, address)) =
            request.split_once("=0x").and_then(|(name, n)| Some((name.as_bytes(), u64::from_str_radix(n, 16).ok()?)))
        else {
            eprintln!("expected --section-start=NAME=0xADDRESS");
            return ExitCode::from(2);
        };
        starts.push((name, address));
    }
    let Ok(files) = args[starts.len() + usize::from(reserved || no_relax)..]
        .iter()
        .map(std::fs::read)
        .collect::<Result<Vec<_>, _>>()
    else {
        eprintln!("cannot read ELF files");
        return ExitCode::from(2);
    };
    let [image, objects @ ..] = files.as_slice() else {
        eprintln!(
            "usage: validate-aarch64 [--reserved | --no-relax | --section-start=NAME=0xADDRESS]... IMAGE OBJECT..."
        );
        return ExitCode::from(2);
    };
    let inputs = objects.iter().map(Vec::as_slice).collect::<Vec<_>>();
    let result = if reserved {
        bald_validate_aarch64::validate_reserved(&inputs, image)
    } else if no_relax {
        bald_validate_aarch64::validate_unrelaxed(&inputs, image)
    } else {
        bald_validate_aarch64::validate_at(&inputs, image, &starts)
    };
    match result {
        Ok(r) => {
            println!(
                "verified AArch64: {} contributions, {} fields, {} bytes, {} globals, {} veneers, {} relaxations, {} GOT slots",
                r.sections, r.fields, r.bytes, r.globals, r.veneers, r.relaxations, r.got_slots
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
