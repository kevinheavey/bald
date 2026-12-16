#![cfg(kani)]
#![feature(pattern)]

pub mod address_split;
pub mod address_steps;
pub mod support;

#[kani::proof]
#[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, support::unexpected_trace)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, address_steps::unexpected_error_drop)]
#[kani::stub(std::fmt::format, address_steps::unexpected_format)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::stub(str::split_once, address_split::split_address_key)]
#[kani::unwind(24)]
fn coff_address_requests_large_address() {
    if kani::any() {
        address_steps::check_address_step::<0>();
    } else {
        address_steps::check_address_step::<1>();
    }
}
