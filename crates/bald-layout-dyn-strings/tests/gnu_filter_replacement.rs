#![cfg(kani)]

pub mod filtees;

use filtees::check_offsets;

#[kani::proof]
#[kani::stub(std::fmt::format, filtees::unexpected_format)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, filtees::unexpected_drop)]
#[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, filtees::unexpected_trace)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(4)]
fn gnu_filter_replacement_reaches_the_loader_string_offsets() {
    let byte = [b'a' + (kani::any::<u8>() & 15)];
    check_offsets(false, std::str::from_utf8(&byte).unwrap());
    kani::cover!(byte[0] == b'a', "GNU duplicate names");
    kani::cover!(byte[0] != b'a', "GNU distinct names");
}
