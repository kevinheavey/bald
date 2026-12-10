#![cfg(kani)]
#![feature(pattern)]

pub mod address_split;

#[kani::proof]
#[kani::unwind(2)]
fn address_key_split_matches_the_standard_library() {
    const ADDRESS_KEYS: [&str; 4] = ["highentropyva", "highentropyva:no", "largeaddressaware", "largeaddressaware:no"];
    let index: usize = kani::any();
    kani::assume(index < ADDRESS_KEYS.len());
    let word = ADDRESS_KEYS[index];
    assert_eq!(address_split::split_address_key(word, ':'), word.split_once(':'));
}
