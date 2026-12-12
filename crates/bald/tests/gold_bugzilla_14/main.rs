//! Reproducers from GNU gold's bug tracker (sourceware.org/bugzilla,
//! product binutils, component gold), PRs 23646-25872, run against Bald to
//! check whether it shares each bug. Each test names its PR
//! (`pr_NNNNN_...`) and asserts the correct behaviour (what gold's fix or
//! GNU ld does); a test Bald fails is ignored with the reason.

#![cfg(not(windows))]

use bald_test_support_gold::{Fixture, no_crash, rejected, stderr, stdout, x86_64_linux};

mod cross;
mod lto;
mod malformed;
mod scripts;
mod x86;
