#![cfg(kani)]

use bald_args_pe::PeArgs;
use bald_args_state::pe_sizes::{SizeErrors, SizeField};
use std::mem::ManuallyDrop;

// Each error carries the identity of the originating operand. Destruction of
// superseded diagnostics is outside the option-resolution property.
pub fn discard_error(_: &mut anyhow::Error) {}

fn request(bad: bool, tag: u8, value: (u64, Option<u64>)) -> anyhow::Result<(u64, Option<u64>)> {
    if bad { Err(anyhow::Error::msg(tag)) } else { Ok(value) }
}

#[kani::proof]
#[kani::unwind(8)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, discard_error)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
fn only_the_winning_stack_and_heap_errors_reach_llvm_diagnostics() {
    let mut pe = ManuallyDrop::new(PeArgs::default());
    let mut errors = ManuallyDrop::new(SizeErrors::default());
    let bad_stack: bool = kani::any();
    let bad_heap: bool = kani::any();
    errors.set_llvm(&mut pe, SizeField::Stack, request(bad_stack, 1, (5, Some(6))));
    errors.set_llvm(&mut pe, SizeField::Heap, request(bad_heap, 2, (7, Some(8))));
    let stack: bool = kani::any();
    let bad: bool = kani::any();
    let value: (u64, Option<u64>) = kani::any();
    errors.set_llvm(&mut pe, if stack { SizeField::Stack } else { SizeField::Heap }, request(bad, 3, value));
    let selected_stack = if stack { bad.then_some(3) } else { bad_stack.then_some(1) };
    let selected_heap = if stack { bad_heap.then_some(2) } else { bad.then_some(3) };
    let result = ManuallyDrop::new(errors.finish());
    let expected = selected_stack.or(selected_heap);
    assert_eq!(result.is_err(), expected.is_some());
    if let Err(error) = result.as_ref() {
        assert_eq!(error.downcast_ref::<u8>().copied(), expected);
    }
    if !bad {
        let pair = if stack {
            (pe.header.stack_reserve, pe.header.stack_commit)
        } else {
            (pe.header.heap_reserve, pe.header.heap_commit)
        };
        assert_eq!(pair, (value.0, value.1.unwrap_or(4096)));
    }
    kani::cover!(bad_stack && bad_heap && stack && !bad && expected == Some(2));
    kani::cover!(bad_stack && !bad_heap && !stack && bad && expected == Some(1));
    kani::cover!(bad_stack && !bad_heap && stack && !bad && result.is_ok());
}
