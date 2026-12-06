#![cfg(kani)]

use bald_args_spelling::JoinedValues;

fn collects(option: &'static str) -> bool {
    let words = [option, "-Lghost"];
    let mut words = words.iter().copied();
    JoinedValues::new(&mut words, true).lld_library_paths().next().is_some()
}

#[kani::proof]
#[kani::unwind(5)]
fn lld_search_path_operand_role() {
    let owner_is_search: bool = kani::any();
    let recorded = if owner_is_search { collects("-L") } else { collects("-o") };
    assert_eq!(recorded, owner_is_search);
}
