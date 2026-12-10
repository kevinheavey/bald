#![cfg(kani)]

pub mod address_steps;

#[kani::proof]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, address_steps::unexpected_error_drop)]
#[kani::stub(std::fmt::format, address_steps::unexpected_format)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(2)]
fn coff_address_requests_nx() {
    if kani::any() {
        address_steps::check_address_step::<4>();
    } else {
        address_steps::check_address_step::<5>();
    }
}
