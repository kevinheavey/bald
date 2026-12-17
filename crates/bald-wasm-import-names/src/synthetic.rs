//! The synthetic globals a link defines, by their selected ABI spelling.
use bald_wasm_options::{Options, SyntheticGlobal};
use hashbrown::HashMap;

/// Whether `name` is one of the synthetic globals the link defines.
pub fn defines(synthetic_global_ids: &HashMap<SyntheticGlobal, u32>, name: &str) -> bool {
    SyntheticGlobal::of(name).is_some_and(|global| synthetic_global_ids.contains_key(&global))
}

pub fn synthetic_global(opts: &Options, name: &str) -> Option<SyntheticGlobal> {
    use SyntheticGlobal::{
        InitStackPointer, InitTlsBase, MemoryBase, StackPointer, TableBase, TlsAlign, TlsBase, TlsSize,
    };
    let global = SyntheticGlobal::of(name)?;
    let selected = match global {
        StackPointer | InitStackPointer => name == opts.stack_pointer_name(),
        TlsBase | InitTlsBase => name == opts.tls_base_name(),
        TlsSize | TlsAlign | MemoryBase | TableBase => true,
    };
    selected.then_some(global)
}

#[test]
fn synthetic_globals_follow_the_selected_abi_spelling() {
    let opts = Options::default();
    assert_eq!(synthetic_global(&opts, opts.stack_pointer_name()).unwrap().name(), opts.stack_pointer_name());
    assert_eq!(synthetic_global(&opts, "__memory_base"), Some(SyntheticGlobal::MemoryBase));
    for name in ["__memory_base_", "__init_stack_pointer", "user"] {
        assert_eq!(synthetic_global(&opts, name), None);
    }
}
