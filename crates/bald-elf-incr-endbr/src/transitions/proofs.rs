//! The GNU PIE guard tracks which hidden symbol a record calls through PLT32.
use super::hidden_call_changed;
use bald_elf_incr_endbr_codec::{Binding, Member};
use bald_elf_types::R_X86_64_PLT32;

#[kani::proof]
#[kani::unwind(4)]
fn hidden_call_decision_agrees_with_symbol_demand() {
    let indices: [u32; 2] = kani::any();
    kani::assume(indices[0] < indices[1]);
    let hidden: [bool; 2] = kani::any();
    let member = Member {
        bindings: vec![
            Binding { index: indices[0], gnu_hidden: hidden[0], address: 0 },
            Binding { index: indices[1], gnu_hidden: hidden[1], address: 0 },
        ],
        name: String::new(),
        heads: Vec::new(),
        references: Vec::new(),
        owner: None,
    };
    let old: [u8; 24] = kani::any();
    let new: [u8; 24] = kani::any();
    let call = |row: &[u8; 24]| {
        let info = u64::from_le_bytes(row[8..16].try_into().unwrap());
        (info as u32 == R_X86_64_PLT32).then_some((info >> 32) as u32)
    };
    let before = call(&old);
    let after = call(&new);

    // Complete any missing bindings arbitrarily, with the same visibility
    // for repeated uses of an index. Every definitive answer must agree with
    // *every* such completion, even when the cache has only partial facts.
    let unknown_before: bool = kani::any();
    let unknown_after: bool = kani::any();
    let is_hidden = |symbol: &u32| {
        if *symbol == indices[0] {
            hidden[0]
        } else if *symbol == indices[1] {
            hidden[1]
        } else if Some(*symbol) == before {
            unknown_before
        } else {
            unknown_after
        }
    };
    let decision = hidden_call_changed(&member, &old, &new);
    if let Some(changed) = decision {
        assert_eq!(changed, before.filter(is_hidden) != after.filter(is_hidden));
    }
    let known = |symbol: Option<u32>| symbol.is_none_or(|index| indices.contains(&index));
    if before == after || known(before) && known(after) {
        assert!(decision.is_some());
    }
    kani::cover!(decision == Some(true) && before.is_some() && after.is_some(), "PLT call retargeted");
    kani::cover!(decision.is_none(), "missing visibility prevents a decision");
}
