#![cfg(kani)]

use bald_pe_write_validate::{ValidationOptions, validate_options};
use std::mem::ManuallyDrop;
use std::sync::atomic::{AtomicBool, Ordering};

pub fn without_message(_: std::fmt::Arguments<'_>) -> String {
    String::new()
}

pub fn unexpected_error_drop(_: &mut anyhow::Error) {
    panic!("no error is dropped while validating this fixture");
}

static EXPECT_WIDTH_ERROR: AtomicBool = AtomicBool::new(false);

// Stop at the production invalid-invocation constructor. Link checks inspect
// the returned diagnostic, its priority among fields, and output suppression.
pub fn width_rejected<M>(_: M) -> anyhow::Error {
    assert!(EXPECT_WIDTH_ERROR.load(Ordering::Relaxed));
    kani::cover!(true, "out-of-range PE32 request reaches invalid-invocation");
    kani::assume(false);
    unreachable!()
}

#[kani::proof]
#[kani::unwind(8)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_error_drop)]
#[kani::stub(std::fmt::format, without_message)]
#[kani::stub(bald_error::invalid_invocation, width_rejected)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
fn only_pe32_rejects_a_stack_or_heap_size_that_exceeds_its_field() {
    if kani::any() {
        check_machine(0x14c);
    } else if kani::any() {
        check_machine(0x8664);
    } else {
        check_machine(0xaa64);
    }
}

fn check_machine(machine: u16) {
    let fields: [u64; 4] = kani::any();
    let options = ValidationOptions {
        machine,
        file_alignment: 512,
        section_alignment: 4096,
        stack_reserve: fields[0],
        stack_commit: fields[1],
        heap_reserve: fields[2],
        heap_commit: fields[3],
    };
    let fits = fields.iter().all(|field| u32::try_from(*field).is_ok());
    let rejects = machine == 0x14c && !fits;
    EXPECT_WIDTH_ERROR.store(rejects, Ordering::Relaxed);
    let result = ManuallyDrop::new(validate_options(&[], &[], options));
    assert!(!rejects && result.is_ok());
    kani::cover!(machine == 0x14c && fits && fields[1] > fields[0]);
    kani::cover!(machine == 0xaa64 && fields[3] == u64::MAX && result.is_ok());
}
