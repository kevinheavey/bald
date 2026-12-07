//! Deferred scalar changes become word writes to a persisted RELA snapshot.
//! Replay the returned edits at their reported ordinals and compare all bytes.
#![cfg(kani)]
use bald_elf_incr_route::scalar_changes;
use bald_elf_types::{
    Arch, R_X86_64_32, R_X86_64_32S, R_X86_64_64, R_X86_64_NONE, R_X86_64_PC32, R_X86_64_PC64, R_X86_64_PLT32,
};

fn allowed(old: &[u8; 24], new: &[u8; 24]) -> bool {
    let kind = |row: &[u8; 24]| u32::from_le_bytes(row[8..12].try_into().unwrap());
    let pc32 = |kind| matches!(kind, R_X86_64_PC32 | R_X86_64_PLT32);
    old[..8] == new[..8]
        && match kind(old) {
            R_X86_64_NONE => old == new,
            R_X86_64_64 | R_X86_64_32 | R_X86_64_32S | R_X86_64_PC64 => kind(old) == kind(new),
            k => pc32(k) && pc32(kind(new)),
        }
}

#[kani::proof]
#[kani::unwind(25)]
fn replay_deferred_scalar_change_reconstructs_record() {
    let old: [u8; 24] = kani::any();
    let new: [u8; 24] = kani::any();
    let result = scalar_changes(Arch::X86_64, &old, &new);
    assert_eq!(result.is_some(), old != new && allowed(&old, &new));
    let Some(changes) = result else { return };
    let [change] = &changes[..] else { unreachable!("a single changed record emits one edit") };
    assert_eq!(change.ordinal, 0);
    assert_eq!(change.mask & !0xf, 0);

    let mut replay = old;
    for i in 0..4 {
        let field = 8 + i * 4..12 + i * 4;
        let write = change.mask & (1 << i) != 0;
        assert_eq!(write, old[field.clone()] != new[field.clone()]);
        if write {
            replay[field].copy_from_slice(&change.words[i].to_le_bytes());
        }
    }
    assert!(replay == new);
    kani::cover!(change.mask == 15, "kind, symbol and both addend words change");
}

#[kani::proof]
#[kani::unwind(25)]
fn deferred_scalar_edits_keep_their_input_ordinals() {
    let mut row = [0u8; 24];
    row[8..12].copy_from_slice(&R_X86_64_PC32.to_le_bytes());
    let old = [row; 2];
    let mut new = old;
    for record in &mut new {
        record[12] = kani::any();
    }
    let edits = scalar_changes(Arch::X86_64, old.as_flattened(), new.as_flattened());
    let changed = [new[0][12] != 0, new[1][12] != 0];
    let count = usize::from(changed[0]) + usize::from(changed[1]);
    assert_eq!(edits.is_some(), count > 0);
    if let Some(edits) = edits {
        assert_eq!(edits.len(), count);
        if changed[0] {
            assert_eq!(edits[0].ordinal, 0);
        }
        if changed[1] {
            let second = &edits[usize::from(changed[0])];
            assert_eq!(second.ordinal, 1);
            assert_eq!(second.mask, 2);
            assert_eq!(second.words[1], u32::from(new[1][12]));
        }
    }
}
