import PePlacements
import EachMut


/-! What moves with an output section: the offsets of all that is in it. See clanker-docs/pe-link-claim.md. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_placements PartialLoop EachMut
open bald_pe_write_plan (Placement)
namespace PeMoves

/-- The image has it. -/
def Kept (p : Placement) : Prop := p.disposition = .Retained

/-- What is in section `out` at `start` or behind goes up by `by_`. -/
def Shifted (out : Std.U32) (start by_ : Nat) (p q : Placement) : Prop :=
  (Kept p ∧ p.out = out ∧ start ≤ p.off.val → q = {p with off := q.off} ∧ q.off.val = p.off.val+by_) ∧ (¬(Kept p ∧ p.out = out ∧ start ≤ p.off.val) → q = p)

/-- What is in section `source` goes to the offset `by_` in `target`. -/
def Joined (source target : Std.U32) (by_ : Nat) (p q : Placement) : Prop :=
  (Kept p ∧ p.out = source → q = {p with out := target, off := q.off} ∧ q.off.val = p.off.val+by_) ∧ (¬(Kept p ∧ p.out = source) → q = p)

private theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

private theorem dropped (p : Placement) : ∃ b, p.dropped = ok b ∧ (b = true ↔ ¬Kept p) := by
  unfold Placement.dropped Kept
  cases h : p.disposition
  · exact ⟨false,by simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,bald_pe_write_plan.Disposition.Insts.CoreCmpPartialEqDisposition.eq],by simp⟩
  all_goals exact ⟨true,by simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,bald_pe_write_plan.Disposition.Insts.CoreCmpPartialEqDisposition.eq]; decide,by simp⟩

private theorem added {a b x : Std.U64} (h : Std.U64.checked_add a b = some x) : x.val = a.val+b.val := by
  have s := Std.U64.checked_add_bv_spec a b
  rw [h] at s
  exact s.2.1

private theorem gave_up {e : Option Never} {r : Option Unit} (h : core.option.FromResidual.from_residual Unit e = ok r) : r ≠ some () := by
  cases e with
  | some n => cases n
  | none => rintro rfl; simp [core.option.FromResidual.from_residual] at h

private theorem went_on {α : Type} {o : Option α} {x : α} (h : core.option.Try.branch o = ok (.Continue x)) : o = some x := by
  cases o <;> simp_all [core.option.Try.branch]

/-- **All behind a place goes up.** -/
theorem shift_ok (p : Placements) (out : Std.U32) (start by_ : Std.U64) :
    Gives (p.shift out start by_) fun r => r.1 = some () → List.Forall₂ (Shifted out start.val by_.val) p.stored.val r.2.stored.val ∧ r.2.slots = p.slots ∧ r.2.collected = p.collected := by
  unfold Placements.shift
  refine Gives.step (m := alloc.vec.IntoIteratorMutVec.into_iter p.stored) fun ⟨it,into⟩ hit => ?_
  cases ok_inj hit
  refine Gives.step fun ⟨r,back⟩ hr => Gives.ret fun some_ => ⟨?_,rfl,rfl⟩
  refine each p.stored.slice (Shifted out start.val by_.val) ?_ _ hr some_
  intro i back
  unfold Placements.shift_loop.body
  refine Gives.step fun ⟨o,it1,write⟩ hn => ?_
  rw [next_mut] at hn
  cases here : p.stored.slice.val[i]? with
  | none =>
    rw [here] at hn
    cases ok_inj hn
    exact Gives.ret fun _ => ⟨List.getElem?_eq_none_iff.mp here,rfl⟩
  | some x =>
    rw [here] at hn
    cases ok_inj hn
    dsimp only
    obtain ⟨b,run,kept_⟩ := dropped x
    refine Gives.step (m := x.dropped) fun b' hb => ?_
    cases ok_inj (run.symm.trans hb)
    split
    · rename_i gone
      exact Gives.ret ⟨x,x,rfl,⟨fun h => (kept_.mp gone h.1).elim,fun _ => rfl⟩,rfl⟩
    · rename_i kept
      refine Gives.step (m := bald_pe_write_types.OutputSectionId.Insts.CoreCmpPartialEqOutputSectionId.eq x.out out) fun s hs => ?_
      have hs : decide (x.out = out) = s := ok_inj hs
      split
      · rename_i same
        have same : x.out = out := by simpa [← hs] using same
        split
        · rename_i behind
          refine Gives.step fun o1 ho1 => Gives.step fun cf went => ?_
          split
          · rename_i a
            cases went_on went
            have sum := added (show Std.U64.checked_add x.off by_ = some a by simpa [lift] using ho1)
            exact Gives.ret ⟨x,{x with off := a},rfl,⟨fun _ => ⟨rfl,sum⟩,fun no => (no ⟨Classical.not_not.mp fun h => kept (kept_.mpr h),same,behind⟩).elim⟩,rfl⟩
          · exact Gives.step fun _ up => Gives.ret fun h => (gave_up up h).elim
        · rename_i before
          exact Gives.ret ⟨x,x,rfl,⟨fun h => (before h.2.2).elim,fun _ => rfl⟩,rfl⟩
      · rename_i other
        have other : ¬_ := of_decide_eq_false (hs.trans (by simpa using other))
        exact Gives.ret ⟨x,x,rfl,⟨fun h => (other h.2.1).elim,fun _ => rfl⟩,rfl⟩

/-- **All of a section goes to another.** -/
theorem join_ok (p : Placements) (source target : Std.U32) (by_ : Std.U64) :
    Gives (p.join source target by_) fun r => r.1 = some () → List.Forall₂ (Joined source target by_.val) p.stored.val r.2.stored.val ∧ r.2.slots = p.slots ∧ r.2.collected = p.collected := by
  unfold Placements.join
  refine Gives.step (m := alloc.vec.IntoIteratorMutVec.into_iter p.stored) fun ⟨it,into⟩ hit => ?_
  cases ok_inj hit
  refine Gives.step fun ⟨r,back⟩ hr => Gives.ret fun some_ => ⟨?_,rfl,rfl⟩
  refine each p.stored.slice (Joined source target by_.val) ?_ _ hr some_
  intro i back
  unfold Placements.join_loop.body
  refine Gives.step fun ⟨o,it1,write⟩ hn => ?_
  rw [next_mut] at hn
  cases here : p.stored.slice.val[i]? with
  | none =>
    rw [here] at hn
    cases ok_inj hn
    exact Gives.ret fun _ => ⟨List.getElem?_eq_none_iff.mp here,rfl⟩
  | some x =>
    rw [here] at hn
    cases ok_inj hn
    dsimp only
    obtain ⟨b,run,kept_⟩ := dropped x
    refine Gives.step (m := x.dropped) fun b' hb => ?_
    cases ok_inj (run.symm.trans hb)
    split
    · rename_i gone
      exact Gives.ret ⟨x,x,rfl,⟨fun h => (kept_.mp gone h.1).elim,fun _ => rfl⟩,rfl⟩
    · rename_i kept
      refine Gives.step (m := bald_pe_write_types.OutputSectionId.Insts.CoreCmpPartialEqOutputSectionId.eq x.out source) fun s hs => ?_
      have hs : decide (x.out = source) = s := ok_inj hs
      split
      · rename_i same
        have same : x.out = source := by simpa [← hs] using same
        refine Gives.step fun o1 ho1 => Gives.step fun cf went => ?_
        split
        · rename_i a
          cases went_on went
          have sum := added (show Std.U64.checked_add x.off by_ = some a by simpa [lift] using ho1)
          exact Gives.ret ⟨x,{x with out := target, off := a},rfl,⟨fun _ => ⟨rfl,sum⟩,fun no => (no ⟨Classical.not_not.mp fun h => kept (kept_.mpr h),same⟩).elim⟩,rfl⟩
        · exact Gives.step fun _ up => Gives.ret fun h => (gave_up up h).elim
      · rename_i other
        have other : ¬_ := of_decide_eq_false (hs.trans (by simpa using other))
        exact Gives.ret ⟨x,x,rfl,⟨fun h => (other h.2).elim,fun _ => rfl⟩,rfl⟩

/-- Where that leaves a section, as `Packed.Step.shift` has it. -/
theorem Shifted.place {out : Std.U32} {start by_ : Nat} {p q : Placement} (h : Shifted out start by_ p q) (kept : Kept p) :
    Kept q ∧ (q.out,q.off.val) = if p.out = out ∧ start ≤ p.off.val then (p.out,p.off.val+by_) else (p.out,p.off.val) := by
  split
  · rename_i c
    obtain ⟨e,sum⟩ := h.1 ⟨kept,c⟩
    rw [sum]
    rw [e]
    exact ⟨kept,rfl⟩
  · rename_i c
    rw [h.2 fun x => c x.2]
    exact ⟨kept,rfl⟩

/-- As `Packed.Step.merge` has it. -/
theorem Joined.place {source target : Std.U32} {by_ : Nat} {p q : Placement} (h : Joined source target by_ p q) (kept : Kept p) :
    Kept q ∧ (q.out,q.off.val) = if p.out = source then (target,p.off.val+by_) else (p.out,p.off.val) := by
  split
  · rename_i c
    obtain ⟨e,sum⟩ := h.1 ⟨kept,c⟩
    rw [sum]
    rw [e]
    exact ⟨kept,rfl⟩
  · rename_i c
    rw [h.2 fun x => c x.2]
    exact ⟨kept,rfl⟩

#print axioms shift_ok
#print axioms join_ok
end PeMoves
