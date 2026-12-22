//! Copy optional runtime-libcall hints from the already selected libLTO.
use crate::{Generator, Lib, Owned, runtime};
use anyhow::{Context, Result};
use bald_dynamic_library::exports::RuntimeSymbols;

pub(super) fn query(lib: &Lib) -> Result<Option<Vec<Vec<u8>>>> {
    let _operation = runtime::operation();
    let handle = lib.handle();
    let Some(symbols) = RuntimeSymbols::find(handle) else {
        return Ok(None);
    };
    // Creating a generator initializes libLTO's target registry.
    let _generator = Owned::generator(lib, Generator::Regular)?;
    let mut names = symbols.read().context("libLTO returned no valid runtime symbol list")?;
    names.retain(|name| !name.is_empty());
    // New LLVMs can return an empty unknown-target list. Callers then use
    // target-aware fallback facts rather than treating it as an empty ABI.
    Ok((!names.is_empty()).then_some(names))
}
