#![cfg(kani)]

use bald_llvm_lto_types::{ThinLto, Tuning};
use bald_pe_lto_support::{adapter, index_only};
use std::path::Path;

#[kani::proof]
#[kani::unwind(12)]
fn coff_only_passes_list_imports_and_native_object_to_an_indexing_backend() {
    let configured: bool = kani::any();
    let indexing: bool = kani::any();
    let list: bool = kani::any();
    let imports: bool = kani::any();
    let native: bool = kani::any();
    let multiple: bool = kani::any();
    let mut tuning = Tuning::default();
    if configured {
        let mut thin =
            ThinLto { emit_imports: imports, native_object: native.then(|| "out.obj".into()), ..Default::default() };
        if indexing {
            thin.index_only.request(list.then_some(Path::new("modules")));
        }
        tuning.thin_lto = Some(Box::new(thin));
    }
    let handed = adapter(&tuning, multiple);
    let active = configured && indexing;
    assert_eq!(index_only(&tuning), active);
    assert_eq!(handed.index_only.enabled(), active);
    assert_eq!(
        handed.index_only.list().map(|p| p.as_os_str().as_encoded_bytes()),
        (active && list).then_some(&b"modules"[..])
    );
    assert_eq!(handed.emit_imports, active && imports);
    assert_eq!(
        handed.native_object.as_deref().map(|p| p.as_os_str().as_encoded_bytes()),
        (active && native).then_some(&b"out.obj"[..])
    );
    assert_eq!(handed.force_multiple, multiple);
    kani::cover!(configured && !indexing && imports && native, "ordinary backend suppresses both index side outputs");
    kani::cover!(active && list && native && imports, "indexing forwards all three output requests");
}
