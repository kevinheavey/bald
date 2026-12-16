#![cfg(kani)]

use bald_lto_index::Plan;
use std::path::Path;

#[allow(dead_code, reason = "called by a Kani stub")]
fn ordinary_process() -> bool {
    false
}

fn check<const EMPTY: bool>() {
    let first = "thinlto-index-only=L";
    let second = if EMPTY { "thinlto-index-only=" } else { "thinlto-index-only" };
    let mut options = vec![first.into(), "bald-thinlto-emit-index-files".into(), second.into()];
    let plan = std::mem::ManuallyDrop::new(Plan::take(
        "LLVMgold.so",
        &mut options,
        Path::new("out"),
        bald_lto_abi::OutputKind::Relocatable,
        &[],
    ));
    assert!(plan.is_none(), "ordinary index-only links delegate directly to the plugin");
    assert_eq!(options.len(), 2);
    assert_eq!(options[0].as_bytes(), first.as_bytes());
    assert_eq!(options[1].as_bytes(), second.as_bytes());
}

#[kani::proof]
#[kani::stub(bald_env::isolated::active, ordinary_process)]
#[kani::unwind(32)]
fn elf_preserves_index_list_operands_in_order_for_the_gold_plugin() {
    if kani::any() {
        check::<true>();
        kani::cover!(true, "joined empty list reaches LLVMgold");
    } else {
        check::<false>();
        kani::cover!(true, "bare enable reaches LLVMgold");
    }
}
