use SyntheticGlobal::{MemoryBase, StackPointer, TableBase, TlsAlign, TlsBase, TlsSize};
use bald_wasm_import_names::synthetic::Globals;
use bald_wasm_options::{Options, SyntheticGlobal};
use bald_wasm_output_kind::{OutputKind, Threading};

#[test]
fn provisional_ids_and_mutability_follow_first_reference() {
    let mut globals = Globals::default();
    assert_eq!(globals.intern(TableBase, false), (0, false));
    assert_eq!(globals.intern(TableBase, true), (0, false));
    globals.intern(TlsBase, true);
    globals.intern(MemoryBase, false);
    globals.intern(StackPointer, true);
    assert!(globals.order(false));
    assert!(!globals.order(false));
    assert_eq!(globals.entries, [(StackPointer, true), (MemoryBase, false), (TableBase, false), (TlsBase, true)]);
    assert!(globals.order(true));
    for (index, name) in [StackPointer, TlsBase, MemoryBase, TableBase].into_iter().enumerate() {
        assert_eq!(globals.ids[&name], index as u32);
        assert_eq!(globals.entries[index].0, name);
    }
}

#[test]
fn pic_tls_mutability_depends_on_live_use() {
    let mut opts = Options { export_all: true, ..Options::default() };
    opts.module.kind = OutputKind::Pie;
    for live in [false, true] {
        let mut globals = Globals::default();
        globals.single_tls(&opts, || unreachable!(), || live);
        assert_eq!(globals.entries, [(TlsBase, live)]);
    }
    let mut referenced = Globals::default();
    referenced.intern(TlsBase, false);
    referenced.single_tls(&opts, || unreachable!(), || unreachable!());
    assert_eq!(referenced.entries, [(TlsBase, true)]);
}

#[test]
fn memory_initialization_can_need_a_collected_tls_base() {
    let opts = Options { threading: Threading::SharedMemory, ..Options::default() };
    let mut globals = Globals::default();
    let mut init_tls = false;
    let collected = globals.thread_tls(&opts, &mut init_tls, true);
    assert!(collected.init_tls);
    assert_eq!(collected.globals, [TlsBase, TlsSize, TlsAlign]);
    assert_eq!(globals.entries, [(TlsBase, true)]);
}
