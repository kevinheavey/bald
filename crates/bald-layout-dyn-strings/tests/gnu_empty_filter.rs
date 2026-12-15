#![cfg(kani)]

pub mod filtees;

use filtees::check_offsets;

#[kani::proof]
#[kani::stub(std::fmt::format, filtees::unexpected_format)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, filtees::unexpected_drop)]
#[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, filtees::unexpected_trace)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(4)]
fn gnu_empty_filter_reaches_the_loader_string_offsets() {
    check_offsets(false, "");
}
