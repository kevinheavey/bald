//! Observe every current builtin, all two-byte operator codes (including
//! misses) and every one-byte abbreviation. Emit every field on a hit.
use bald_itanium_demangle_ast::{BFLOAT16, builtin_info, operator, operator_info, standard_substitution};

fn main() {
    for index in 0..=BFLOAT16 as usize {
        println!("{} {:?}", index, builtin_info(index));
    }
    for word in 0u16..=u16::MAX {
        if let Some(index) = operator(word.to_be_bytes()) {
            println!("{} {} {:?}", word, index, operator_info(index));
        }
    }
    for byte in 0u8..=u8::MAX {
        println!("{} {:?}", byte, standard_substitution(byte));
    }
}
