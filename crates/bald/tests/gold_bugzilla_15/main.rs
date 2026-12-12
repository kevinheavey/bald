//! Reproducers from GNU gold's bug tracker (sourceware.org/bugzilla,
//! product binutils, component gold), PRs 25903-28098, run against Bald to
//! check whether it shares each bug. Each test names its PR
//! (`pr_NNNNN_...`) and asserts the correct behaviour (what gold's fix or
//! GNU ld does); a test Bald fails is ignored with the reason.

#![cfg(not(windows))]

use bald_test_support_gold::{Fixture, rejected, stderr, stdout};

mod objects;
mod powerpc;
mod programs;
mod x86;
