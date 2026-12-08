use super::super::walk::{Stack, walk};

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
    use crate::population::walk::Three;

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
}
