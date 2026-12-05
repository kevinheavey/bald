#![cfg(kani)]

use bald_args_common::MultipleDefinitions;

const ALLOW: u8 = 0;
const DENY: u8 = 1;
const MULDEFS: u8 = 2;

fn apply(policy: &mut MultipleDefinitions, token: u8) {
    match token {
        ALLOW => policy.set_long_option(true),
        DENY => policy.set_long_option(false),
        MULDEFS => policy.allow_from_z(),
        _ => unreachable!(),
    }
}

// ELF LLD 22.1.8 readConfigs: hasZOption("muldefs") || hasFlag(allow, no_allow, false).
#[kani::proof]
fn lld_multiple_definitions_pairs() {
    let first = kani::any_where(|&t| t <= MULDEFS);
    let second = kani::any_where(|&t| t <= MULDEFS);
    let mut policy = MultipleDefinitions::default();
    apply(&mut policy, first);
    apply(&mut policy, second);
    let z_seen = first == MULDEFS || second == MULDEFS;
    let last_long_allows = second == ALLOW || (second == MULDEFS && first == ALLOW);
    assert!(policy.allowed() == (z_seen || last_long_allows));
}
