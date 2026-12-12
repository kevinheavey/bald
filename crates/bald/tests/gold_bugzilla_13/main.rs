//! Reproducers from GNU gold's bug tracker (sourceware.org/bugzilla,
//! product binutils, component gold), PRs 22566-23644, run against Bald to
//! check whether it shares each bug. Each test names its PR
//! (`pr_NNNNN_...`) and asserts the correct behaviour (what gold's fix or
//! GNU ld does); a test Bald fails is ignored with the reason.

#![cfg(not(windows))]

mod support;
use support::llvm_gold_plugin;

use bald_test_support_gold::{Fixture, have, rejected, stderr, stdout};

mod gc_icf;
mod inputs;
mod options;
mod symbols;
mod targets;
