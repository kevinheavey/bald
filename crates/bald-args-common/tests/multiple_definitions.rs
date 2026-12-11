#![cfg(kani)]

use bald_args_common::MultipleDefinitions;

// ELF LLD's readConfigs: hasZOption("muldefs") || hasFlag(allow, no_allow, false).
// The other personalities that dispatch these options keep positional behavior.
fn expected(lld: bool, saw_muldefs: bool, last_allowed: bool) -> MultipleDefinitions {
    if lld && saw_muldefs {
        MultipleDefinitions::LldMuldefs
    } else if last_allowed {
        MultipleDefinitions::Allow
    } else {
        MultipleDefinitions::Reject
    }
}

#[kani::proof]
fn multiple_definition_defaults() {
    let policy = MultipleDefinitions::default();
    assert_eq!(policy, MultipleDefinitions::Reject);
    assert!(!policy.allowed());
}

#[kani::proof]
fn multiple_definition_transition() {
    let lld: bool = kani::any();
    let saw_muldefs: bool = kani::any();
    let last_allowed: bool = kani::any();
    let mut policy = expected(lld, saw_muldefs, last_allowed);
    let token = kani::any_where(|&t: &u8| t < 3);
    match token {
        0 => policy.set_long_option::<true>(),
        1 => policy.set_long_option::<false>(),
        _ => policy.allow_from_z(lld),
    }
    // For LLD, only long options update the last-long choice. For the other
    // parsers that accept muldefs, it acts as a positional allow.
    let next_last = match token {
        0 => true,
        1 => false,
        _ => !lld || last_allowed,
    };
    let next_seen = saw_muldefs || token == 2;
    assert_eq!(policy, expected(lld, next_seen, next_last));
    assert_eq!(policy.allowed(), (lld && next_seen) || next_last);
}
