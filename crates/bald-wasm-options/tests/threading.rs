#![cfg(kani)]

use bald_wasm_options::{AbiSymbol, Options, SyntheticGlobal};
use bald_wasm_output_kind::{Flag, Requests, ThreadRequests, Threading, link::LinkOptions};
use std::mem::ManuallyDrop;

// Options initializes unrelated hash tables. Their seed cannot affect these ABI choices.
struct FixtureKeys<T>(std::marker::PhantomData<T>);

#[allow(dead_code, reason = "called through Kani stubbing")]
impl<T: 'static> FixtureKeys<T> {
    fn read<F: FnOnce(&T) -> R, R>(_: &'static std::thread::LocalKey<T>, read: F) -> R {
        let seed = std::cell::Cell::new((0u64, 0u64));
        read((&seed as &dyn std::any::Any).downcast_ref::<T>().unwrap())
    }
}

#[kani::proof]
#[kani::unwind(8)]
#[kani::stub(std::thread::LocalKey::<std::cell::Cell<(u64, u64)>>::with, FixtureKeys::<std::cell::Cell<(u64, u64)>>::read)]
fn threading_and_output_requests_select_the_runtime_symbols() {
    let (partial, shared, pie, shared_memory, cooperative): (bool, bool, bool, bool, bool) = kani::any();
    let mut output = Requests::default();
    for (enabled, flag) in [(partial, Flag::Relocatable), (shared, Flag::Shared), (pie, Flag::Pie)] {
        if enabled {
            output.apply(flag);
        }
    }
    let threads = ThreadRequests { shared_memory, cooperative };
    let interfaces = output.interfaces(Default::default(), Default::default(), threads);
    assert_eq!(interfaces.is_err(), shared_memory && cooperative);
    let Ok(interfaces) = interfaces else { return };
    let link = LinkOptions { shared_memory: interfaces.threading == Threading::SharedMemory, ..Default::default() };
    let result = link.validate(output, interfaces.table);
    assert_eq!(result.is_err(), (pie && (shared || partial)) || (partial && shared_memory));
    let Ok(valid) = result else { return };
    let mut opts = ManuallyDrop::new(Options::default());
    opts.threading = interfaces.threading;
    opts.output_kind = valid.kind;

    let tls = shared_memory || cooperative;
    let pic = shared || pie;
    let names = [
        "__wasm_call_ctors",
        if cooperative { "__init_stack_pointer" } else { "__stack_pointer" },
        if cooperative { "__init_tls_base" } else { "__tls_base" },
        "__tls_size",
        "__tls_align",
        "__wasm_init_tls",
    ];
    let present = [true, !pic, tls, tls, tls, tls];
    let slot = usize::from(kani::any::<u8>());
    kani::assume(slot < names.len());
    let symbol = AbiSymbol::ALL[slot];
    assert_eq!(symbol.bit(), 1u8 << slot);
    assert_eq!(symbol.present(&opts), present[slot]);
    let name = symbol.name(&opts).as_bytes();
    let expected = names[slot].as_bytes();
    let at: usize = kani::any();
    assert_eq!(name.len(), expected.len());
    assert_eq!(name.get(at), expected.get(at));

    // The image writer can initialize only the mutable TLS base in PIC output with unshared memory.
    let mutable: bool = kani::any();
    let globals = [(SyntheticGlobal::InitTlsBase, true), (SyntheticGlobal::TlsBase, mutable)];
    assert_eq!(opts.startup_tls_base(&globals), pic && !shared_memory && mutable);
    kani::cover!(partial && shared && cooperative && slot == 2);
    kani::cover!(shared_memory && pie && slot == 5);
    kani::cover!(!tls && !pic && slot == 1);
}
