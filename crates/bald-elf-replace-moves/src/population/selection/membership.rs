use bald_elf_replace_reach::walk::{Stack, walk};

pub(super) enum Change {
    Add,
    Retire,
    Keep,
}

impl Change {
    pub(super) fn between(old: bool, selected: bool) -> Self {
        match (old, selected) {
            (false, true) => Self::Add,
            (true, false) => Self::Retire,
            _ => Self::Keep,
        }
    }
}

pub(super) fn weak_change(old: bool, selected: bool) -> Option<bald_elf_replace_plan::WeakBinding> {
    use bald_elf_replace_plan::WeakBinding;
    match Change::between(old, selected) {
        Change::Add => Some(WeakBinding::Defined),
        Change::Retire => Some(WeakBinding::Undefined),
        Change::Keep => None,
    }
}

/// Direct inputs are eager. A selected input's strong undefined symbols
/// demand their unique providers, including when its sections are GC-dead.
pub(super) fn select<F, S: Stack<usize>>(direct: usize, selected: &mut [bool], providers: F) -> Option<()>
where
    F: FnMut(usize, &mut dyn FnMut(usize)) -> Option<()>,
{
    walk::<_, S>(0..direct, |i| !std::mem::replace(&mut selected[i], true), providers)
}

#[cfg(kani)]
mod proofs {
    use super::{Change, select};
    use bald_elf_replace_reach::walk::bounded::Three;

    #[kani::proof]
    #[kani::unwind(5)]
    fn archive_patch_matches_fresh_scans_after_two_edits() {
        let mut ledger: [bool; 3] = kani::any();
        let mut retired = false;
        for edges in kani::any::<[[u8; 3]; 2]>() {
            let mut selected = [false; 3];
            select::<_, Three>(1, &mut selected, |i, ask| {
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
    #[cfg(test)]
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
            select::<_, Three>(1, &mut selected, |i, ask| {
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
            if let Some(binding) = super::weak_change(old, selected[2]) {
                let target = match binding {
                    WeakBinding::Defined => Target { address, ..Target::default() },
                    WeakBinding::Undefined => Target { weak_undefined: true, ..Target::default() },
                };
                assert!(
                    apply(&mut bytes, 0, false, (bald_elf_types::R_X86_64_64, 1, addend), &target, &context).is_ok()
                );
            }
            assert_eq!(bytes[1..9], oracle(request && transitive));
            assert_eq!((bytes[0], bytes[9]), (original[0], original[9]));
            kani::cover!(old && !selected[2] && address != 0, "retired pointer is rewritten");
            kani::cover!(!old && selected[2] && address != 0, "weak pointer becomes defined");
            old = selected[2];
        }
    }
}
