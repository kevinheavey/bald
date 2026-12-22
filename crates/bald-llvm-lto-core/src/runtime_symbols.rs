//! Copy optional runtime-libcall hints from the already selected libLTO.
use crate::{Lib, MetadataContext, runtime};
use anyhow::{Context, Result, ensure};
use bald_dynamic_library::exports::RuntimeSymbols;
use std::ffi::c_void;

type Create = unsafe extern "C" fn() -> *mut c_void;
type Dispose = unsafe extern "C" fn(*mut c_void);

pub(super) fn query(lib: &Lib) -> Result<Option<Vec<Vec<u8>>>> {
    let _operation = runtime::operation();
    let handle = lib.handle();
    let Some(symbols) = RuntimeSymbols::find(handle) else {
        return Ok(None);
    };
    let create = bald_dynamic_library::symbol!(handle, "lto_codegen_create", Create);
    let dispose = bald_dynamic_library::symbol!(handle, "lto_codegen_dispose", Dispose);
    // SAFETY: creating a generator initializes libLTO's target registry; both
    // entry points belong to this live runtime.
    let raw = unsafe { create() };
    ensure!(!raw.is_null(), "libLTO could not initialize runtime symbols: {}", lib.err());
    let _generator = MetadataContext { raw, dispose };
    let mut names = symbols.read().context("libLTO returned no valid runtime symbol list")?;
    names.retain(|name| !name.is_empty());
    // New LLVMs can return an empty unknown-target list. Callers then use
    // target-aware fallback facts rather than treating it as an empty ABI.
    Ok((!names.is_empty()).then_some(names))
}
