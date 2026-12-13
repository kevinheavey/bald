//! One loaded proof, shared by the image callbacks and all patch attempts.
use super::{Changed, Options, Refused, State};
use bald_elf_replace::Patched;
use bald_elf_replace_state::calls::{Identity, Proof};
type Deltas = Vec<(u32, i32, Option<Identity>)>;
pub(super) struct Calls {
    proof: Proof,
    pending: bald_par::Once<Deltas>,
}
pub(super) struct Update {
    proof: Proof,
    changes: Deltas,
}
impl Calls {
    pub(super) fn new(proof: Proof) -> Self {
        Self { proof, pending: bald_par::Once::new() }
    }
    pub(super) fn proof(&self) -> &Proof {
        &self.proof
    }
    #[expect(clippy::too_many_arguments, reason = "the arguments of patch and the proof that owns its changes")]
    pub(super) fn patch<'a>(
        &'a self,
        par: &bald_par::Par,
        image: &bald_elf_replace_image::Image<'_>,
        state: Option<State>,
        changed: &[Changed<'_>],
        mut options: Options<'a>,
        generation: [u8; 16],
        replan: &bald_elf_replace_replan::Slot,
    ) -> Result<Patched, Refused> {
        options.hidden_call_targets = &self.proof;
        // A refused plan, including a retry, leaves no changes behind.
        let mut patched = bald_elf_replace::patch(par, image, state, changed, &options, generation, replan)?;
        if std::mem::take(&mut patched.gnu_calls_changed) {
            self.stage(std::mem::take(&mut patched.gnu_call_deltas))?;
        }
        Ok(patched)
    }
    fn stage(&self, changes: Deltas) -> Result<(), &'static str> {
        self.pending.set(changes).map_err(|_| "GNU hidden-call changes already accepted")
    }
    pub(super) fn finish(self) -> Option<Update> {
        Some(Update { proof: self.proof, changes: self.pending.into_inner()? })
    }
}
impl Update {
    fn apply(mut self) -> Proof {
        self.proof.apply(&self.changes);
        self.proof
    }
    pub(super) fn save(self, cache: &std::path::Path, generation: [u8; 16]) {
        self.apply().save(cache, generation);
    }
}
#[test]
fn retry_only_updates_the_successful_proof_once() {
    let (first, other) = (Calls::new(Proof::default()), Calls::new(Proof::default()));
    let (a, b) = ((1, 2, 3), (4, 5, 6));
    drop(first.proof().changes(&[(a, 1)]).unwrap());
    first.stage(first.proof().changes(&[(b, 1)]).unwrap().0).unwrap();
    assert!(first.stage(first.proof().changes(&[(a, 1)]).unwrap().0).is_err());
    assert!(other.finish().is_none());
    let proof = first.finish().unwrap().apply();
    assert!(!proof.contains(&a));
    assert_eq!(proof.changes(&[(b, -1)]).unwrap().1, [(b, false)]);
}
