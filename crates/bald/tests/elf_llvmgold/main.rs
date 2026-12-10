//! Rust ports of the LLVMgold lit cases listed in the upstream inventory.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

mod diagnostics;
mod support;
mod targets;
