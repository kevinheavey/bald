//! Match caller resolutions to LLVM's exact symbol order before compilation.
use super::native::File;
use anyhow::{Result, ensure};
use bald_lto_request::decode::{DecodedModule, Symbols};

include!("ordered.rs");

#[cfg(kani)]
mod proofs;
