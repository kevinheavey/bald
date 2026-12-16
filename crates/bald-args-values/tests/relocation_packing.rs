#![cfg(kani)]

pub mod backtrace;

use bald_args_state::ZOptions;
use bald_args_values::handle_z_with_warning;

// Independent table from ELF LLD 22.1.8 Driver.cpp, getPackDynRelocs:
// (RELR, Android, glibc RELR dependency). Two invalid spellings distinguish
// retaining the latest bad value from retaining the first error.
const MODES: [&str; 6] = ["none", "android", "relr", "android+relr", "unknown", "bad"];
const EXPECTED: [Option<[bool; 3]>; 6] = [
    Some([false, false, false]),
    Some([false, true, false]),
    Some([true, false, false]),
    Some([true, true, false]),
    None,
    None,
];

fn observe(z: &ZOptions, prior_mode: usize, override_on: bool) {
    assert!(z.pack_relative_relocs == override_on);
    // Observe the stored format with the override disabled as well: a later
    // nopack-relative-relocs must be able to reveal even a masked invalid value.
    for glibc in [false, z.pack_relative_relocs] {
        let expected = if glibc { Some([true, false, true]) } else { EXPECTED[prior_mode] };
        match z.packing_format.resolve(glibc) {
            Ok(p) => {
                assert!(expected == Some([p.relr(), p.android(), p.glibc()]));
            }
            Err(value) => {
                assert!(expected.is_none() && value == MODES[prior_mode]);
            }
        }
    }
}

#[kani::proof]
#[kani::unwind(12)]
fn lld_relocation_packing_defaults() {
    observe(&ZOptions::default(), 0, false);
}

fn format(z: &mut ZOptions, index: usize) {
    let result = match index {
        0 => z.packing_format.set(MODES[0], true),
        1 => z.packing_format.set(MODES[1], true),
        2 => z.packing_format.set(MODES[2], true),
        3 => z.packing_format.set(MODES[3], true),
        4 => z.packing_format.set(MODES[4], true),
        5 => z.packing_format.set(MODES[5], true),
        _ => unreachable!(),
    };
    assert!(result.is_ok());
}

#[kani::proof]
#[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, backtrace::unexpected_trace)]
#[kani::unwind(32)]
fn lld_relocation_packing_transition() {
    let prior = kani::any_where(|&i| i < MODES.len());
    let switch = kani::any();
    let token = kani::any_where(|&i| i < MODES.len() + 2);
    let mut z = ZOptions::default();
    format(&mut z, prior);
    z.pack_relative_relocs = switch;
    observe(&z, prior, switch);
    let mut recognized = true;
    let mut warn = |_: &str| recognized = false;
    match token {
        6 => {
            assert!(handle_z_with_warning("pack-relative-relocs", &mut z, true, &mut warn).is_ok());
        }
        7 => {
            assert!(handle_z_with_warning("nopack-relative-relocs", &mut z, true, &mut warn).is_ok());
        }
        _ => format(&mut z, token),
    }
    assert!(recognized);
    let last_mode = if token < MODES.len() { token } else { prior };
    let override_on = token == 6 || (token < MODES.len() && switch);
    observe(&z, last_mode, override_on);
}
