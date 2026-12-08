#![cfg(kani)]

use bald_wasm_options::gc::GarbageCollection;
use bald_wasm_output_kind::{Flag, Requests, link::LinkOptions, table};

#[kani::proof]
#[kani::unwind(15)]
fn gc_reporting_follows_the_effective_link_policy() {
    let partial = kani::any();
    let shared = kani::any();
    let pie = kani::any();
    let collect: Option<bool> = kani::any();
    let print = kani::any();
    let mut output = Requests::default();
    if partial {
        output.apply(Flag::Relocatable);
    }
    if shared {
        output.apply(Flag::Shared);
    }
    if pie {
        output.apply(Flag::Pie);
    }
    let link = LinkOptions { gc: collect, ..Default::default() };
    let result = link.validate(output, table::Configured::Ready(table::Policy::default()));
    assert_eq!(result.is_err(), (pie && (partial || shared)) || (partial && collect == Some(true)));
    if let Ok(valid) = result {
        let gc = GarbageCollection::new(valid.gc, print);
        let should_collect = !partial && collect != Some(false);
        assert_eq!(gc.enabled(), should_collect);
        assert_eq!(gc.reports(), print && should_collect);
        kani::cover!(partial && print && !gc.reports());
        kani::cover!(!partial && collect == Some(false) && print && !gc.reports());
        kani::cover!(gc.reports());
    }
}
