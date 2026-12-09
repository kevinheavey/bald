#![cfg(kani)]

use bald_elf_replace_moves::population::selection::membership::{Change, weak_change};
use bald_elf_replace_reach::archive::select;
use bald_elf_replace_reach::walk::bounded::Three;

#[kani::proof]
#[kani::unwind(5)]
fn archive_patch_matches_fresh_scans_after_two_edits() {
    let mut ledger: [bool; 3] = kani::any();
    let mut retired = false;
    for edges in kani::any::<[[u8; 3]; 2]>() {
        let mut selected = [false; 3];
        select::<Three>(1, &mut selected, None, |i, ask| {
            for j in 0..3 {
                if edges[i] & (1 << j) != 0 {
                    ask(j);
                }
            }
            Some(())
        })
        .unwrap();
        // A fresh archive scan starts with direct input zero. The other
        // two members each supply one unique global. Two passes suffice.
        let mut fresh = [true, false, false];
        let mut demanded = edges[0];
        for _ in 0..2 {
            for j in 1..3 {
                if demanded & (1 << j) != 0 {
                    fresh[j] = true;
                    demanded |= edges[j];
                }
            }
        }
        let old = ledger;
        for i in 0..3 {
            match Change::between(ledger[i], selected[i]) {
                Change::Add => ledger[i] = true,
                Change::Retire => ledger[i] = false,
                Change::Keep => {}
            }
        }
        assert_eq!(ledger, fresh);
        kani::cover!(retired && ledger[1] && ledger[2], "both members return after retirement");
        retired = old[1] && old[2] && !ledger[1] && !ledger[2];
    }
}
#[kani::proof]
#[kani::unwind(12)]
fn weak_pointer_bytes_follow_archive_selection_across_edits() {
    use bald_elf_replace_plan::WeakBinding;
    use bald_elf_replace_reloc::{Context, Target, apply};
    let (address, addend): (u64, i64) = kani::any();
    let context = Context { pie: false, shared: false, relax: kani::any(), lld: kani::any(), thread_pointer: None };
    let mut old = kani::any();
    let mut bytes: [u8; 10] = kani::any();
    let original = bytes;
    let oracle = |bound: bool| (if bound { address } else { 0u64 }).wrapping_add_signed(addend).to_le_bytes();
    bytes[1..9].copy_from_slice(&oracle(old));
    for (request, transitive) in kani::any::<[(bool, bool); 2]>() {
        let mut selected = [false; 3];
        select::<Three>(1, &mut selected, None, |i, ask| {
            if i == 0 && request {
                ask(1);
            }
            if i == 1 && transitive {
                ask(2);
            }
            Some(())
        })
        .unwrap();
        // A weak pointer in an unchanged direct object supplies no
        // extraction edge. Its target is member two if a strong path
        // reaches that member. Fixed placement isolates binding changes.
        if let Some(binding) = weak_change(old, selected[2]) {
            let target = match binding {
                WeakBinding::Defined => Target { address, ..Target::default() },
                WeakBinding::Undefined => Target { weak_undefined: true, ..Target::default() },
            };
            assert!(apply(&mut bytes, 0, false, (bald_elf_types::R_X86_64_64, 1, addend), &target, &context).is_ok());
        }
        assert_eq!(bytes[1..9], oracle(request && transitive));
        assert_eq!((bytes[0], bytes[9]), (original[0], original[9]));
        kani::cover!(old && !selected[2] && address != 0, "retired pointer is rewritten");
        kani::cover!(!old && selected[2] && address != 0, "weak pointer becomes defined");
        old = selected[2];
    }
}

/// Extraction records providers in the original input array. After collection
/// removes inactive members, the same provider must still name its own object.
#[kani::proof]
#[kani::unwind(6)]
fn selected_symbol_owners_survive_population_compaction() {
    use bald_elf_replace_reach::archive::SelectedOwner;

    let edges: [u8; 3] = kani::any();
    let mut selected = [false; 3];
    select::<Three>(1, &mut selected, None, |i, ask| {
        for j in 0..3 {
            if edges[i] & (1 << j) != 0 {
                ask(j);
            }
        }
        Some(())
    })
    .unwrap();
    // Direct input 0 is the only initial root. Any simple path to one of the
    // other two owners is either direct or via the remaining owner.
    let fresh = [
        true,
        edges[0] & 2 != 0 || edges[0] & 4 != 0 && edges[2] & 2 != 0,
        edges[0] & 4 != 0 || edges[0] & 2 != 0 && edges[1] & 4 != 0,
    ];
    let mut compacted = [usize::MAX; 3];
    let mut count = 0;
    for (i, keep) in selected.into_iter().enumerate() {
        if keep {
            compacted[count] = i;
            count += 1;
        }
    }
    for (i, owner) in SelectedOwner::positions(&selected).enumerate() {
        assert!(owner.is_some() == fresh[i]);
        if let Some(owner) = owner {
            assert!(owner.index() < count && compacted[owner.index()] == i);
        }
    }
    kani::cover!(fresh == [true, false, true], "a surviving provider follows a discarded owner");
}
