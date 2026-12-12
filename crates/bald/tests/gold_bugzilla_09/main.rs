//! Reproducers from GNU gold's bug tracker (sourceware.org/bugzilla,
//! product binutils, component gold), PRs 18430-19163, run against Bald to
//! check whether it shares each bug. Each test names its PR
//! (`pr_NNNNN_...`) and asserts the correct behaviour (what gold's fix or
//! GNU ld does); a test Bald fails is ignored with the reason.

#![cfg(not(windows))]

mod support;
use support::elf64_sections;

use std::path::Path;

use bald_test_support_gold::{Fixture, no_crash, rejected, stderr, stdout};

mod relocs;
mod scripts;
mod symbols;
