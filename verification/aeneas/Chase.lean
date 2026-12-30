import GcMark
import Straight

/-! One worker of the drain hands over every section that it does not expand. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure
open bald_input_types (InputSectionId)
namespace Chase
set_option linter.unusedSimpArgs false
variable {E S : Type}

/-- What the worker's closures do to the sections it still owes. `Owes todo e s` means that with
the closures in the states `e` and `s`, exactly the sections `todo` are neither expanded nor spawned. -/
structure Contract (expand : core.ops.function.FnMut E (Slice InputSectionId × alloc.vec.Vec InputSectionId)
      (alloc.vec.Vec InputSectionId)) (spawn : core.ops.function.FnMut S (alloc.vec.Vec InputSectionId) Unit)
    (Owes : List InputSectionId → E → S → Prop) (left : E → Nat) : Prop where
  /-- Expanding a batch leaves what it newly marked. Each find leaves fewer sections to mark. -/
  expand : ∀ (batch : Slice InputSectionId) (empty : alloc.vec.Vec InputSectionId) e s, empty.val = [] →
    Owes batch.val e s → ∃ found e', expand.call_mut e (batch,empty) = ok (found,e') ∧ Owes found.val e' s ∧
      (found.val ≠ [] → left e' < left e)
  /-- A spawned batch is no longer owed. -/
  spawn : ∀ (rest : List InputSectionId) (tail : alloc.vec.Vec InputSectionId) e s, 0 < tail.val.length →
    tail.val.length ≤ 64 → Owes (rest ++ tail.val) e s → ∃ s', spawn.call_mut s tail = ok ((),s') ∧ Owes rest e s'

variable {expand : core.ops.function.FnMut E (Slice InputSectionId × alloc.vec.Vec InputSectionId)
    (alloc.vec.Vec InputSectionId)} {spawn : core.ops.function.FnMut S (alloc.vec.Vec InputSectionId) Unit}
  {Owes : List InputSectionId → E → S → Prop} {left : E → Nat}

private theorem hand_over (c : Contract expand spawn Owes left) (e : E) (s : S) (found : alloc.vec.Vec InputSectionId)
    (h : Owes found.val e s) : chase_loop0_loop0 spawn s found ⦃ r => Owes r.2.val e r.1 ⦄ := by
  unfold chase_loop0_loop0
  apply loop.spec_decr_nat (fun p => p.2.val.length) (fun p => Owes p.2.val e p.1) _ _ _ ?_ h
  rintro ⟨s,found⟩ h
  dsimp only at h ⊢
  unfold chase_loop0_loop0.body
  by_cases long : alloc.vec.Vec.len found > BATCH
  · have many : 64 < found.val.length := by
      rw [BATCH] at long
      have : (64#usize).val < (alloc.vec.Vec.len found).val := long
      simpa using this
    obtain ⟨cut,sub,sub_wraps,cut_is⟩ := Straight.minusSize (alloc.vec.Vec.len found) 64#usize
      (by simp; omega)
    have cut_is : cut.val = found.val.length - 64 := by simpa using cut_is
    have at_ : cut.val ≤ found.val.length := by omega
    obtain ⟨tail,kept,split,tail_is,kept_is⟩ : ∃ tail kept : alloc.vec.Vec InputSectionId,
        alloc.vec.Vec.split_off core.clone.CloneGlobal found cut = ok (tail,kept) ∧
          tail.val = found.val.drop cut.val ∧ kept.val = found.val.take cut.val := by
      refine ⟨_,_,by rw [alloc.vec.Vec.split_off,ite_eq_left at_],?_,?_⟩ <;> exact alloc.vec.Vec.from_val _ _
    obtain ⟨s',run,owes⟩ := c.spawn kept.val tail e s (by rw [tail_is]; simp; omega) (by rw [tail_is]; simp; omega)
      (by rw [tail_is,kept_is,List.take_append_drop]; exact h)
    rw [BATCH] at long ⊢
    simp only [long,ite_true,sub,sub_wraps,lift,bind_ok,split,run,uncurry,WP.spec_ok]
    exact ⟨owes,by rw [kept_is]; simp; omega⟩
  · simp only [long,ite_false,uncurry,WP.spec_ok]
    exact h

/-- The worker returns, and then owes nothing. -/
theorem owes_nothing (c : Contract expand spawn Owes left) (batch : alloc.vec.Vec InputSectionId) (e : E) (s : S)
    (h : Owes batch.val e s) : ∃ e' s', chase expand spawn batch e s = ok (e',s') ∧ Owes [] e' s' := by
  suffices spec : chase expand spawn batch e s ⦃ r => Owes [] r.1 r.2 ⦄ by
    obtain ⟨⟨e',s'⟩,run,owes⟩ := Straight.result spec
    exact ⟨e',s',run,owes⟩
  unfold chase chase_loop0
  apply loop.spec_decr_nat (fun p => left p.2.1) (fun p => Owes p.1.val p.2.1 p.2.2.1) _ _ _ ?_ h
  rintro ⟨batch,e,s,found⟩ h
  dsimp only at h ⊢
  unfold chase_loop0.body
  obtain ⟨empty,clear,none⟩ := Straight.result (alloc.vec.Vec.clear_spec found)
  obtain ⟨found,e',run,owes,fewer⟩ := c.expand (alloc.vec.Vec.deref batch) empty e s none
    (by simpa [alloc.vec.Vec.deref] using h)
  by_cases last : found.val = []
  · have is_empty : alloc.vec.Vec.is_empty found = ok true := by simp [alloc.vec.Vec.is_empty,last]
    simp only [clear,bind_ok,run,is_empty,ite_true,uncurry,WP.spec_ok]
    rw [last] at owes
    exact owes
  · have is_empty : alloc.vec.Vec.is_empty found = ok false := by simp [alloc.vec.Vec.is_empty,last]
    obtain ⟨⟨s',kept⟩,handed,owes⟩ := Straight.result (hand_over c e' s found owes)
    simp only [clear,bind_ok,run,is_empty,Bool.false_eq_true,ite_false,handed,core.mem.swap,uncurry,WP.spec_ok]
    exact ⟨owes,fewer last⟩

#print axioms owes_nothing
end Chase
