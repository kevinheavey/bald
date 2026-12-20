import PatchRow

/-! The encoder appends all fields in order and never loses bytes from
the body, count or preceding rows. Only the total wire size must fit. -/
open Aeneas Aeneas.Std Result ControlFlow alloc.vec patch
namespace Wasm.Patch

theorem returned {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

theorem nextItem {α : Type} (s : Slice α) (i : Nat) (x : α) (xs : List α)
    (eq : s.val.drop i = x :: xs) :
    core.slice.iter.IteratorSliceIter.next ⟨s, i⟩ = ok (some x, ⟨s, i+1⟩) := by
  have lt : i < s.val.length := by
    have := congrArg List.length eq
    simp at this
    omega
  have get : s.val[i] = x := by
    have h : s.val[i]? = some x := by rw [← List.head?_drop, eq]; rfl
    simpa [lt] using h
  simp [core.slice.iter.IteratorSliceIter.next, lt]
  exact get

theorem exhausted {α : Type} (s : Slice α) (i : Nat) (eq : s.val.drop i = []) :
    core.slice.iter.IteratorSliceIter.next ⟨s, i⟩ = ok (none, ⟨s, i⟩) := by
  simp [core.slice.iter.IteratorSliceIter.next, Nat.not_lt.mpr (List.drop_eq_nil_iff.mp eq)]

private theorem extend (out : Data) (s : Bytes) (space : out.val.length + s.val.length ≤ Std.Usize.max) :
    Vec.extend_from_slice core.clone.CloneU8 out s ⦃ v => v.val = out.val ++ s.val ⦄ :=
  Vec.extend_from_slice_spec _ _ _ (by intros; rfl) space

private theorem append (s : Slice Reloc) (i : Nat) (r : Reloc) (rs : List Reloc)
    (tail : s.val.drop i = r :: rs) (out : Data) (space : out.val.length + 21 ≤ Std.Usize.max) :
    ∃ v, encode_loop.body ⟨s,i⟩ out = ok (cont (⟨s,i+1⟩,v)) ∧ v.val = out.val ++ (record r).val := by
  obtain ⟨v1,e1,l1⟩ := returned (Vec.push_spec out r.kind (by omega))
  obtain ⟨v2,e2,l2⟩ := returned (extend v1 (word r.offset).to_slice (by simp [l1]; omega))
  obtain ⟨v3,e3,l3⟩ := returned (extend v2 (core.num.U32.to_le_bytes r.index).to_slice
    (by simp [l2,l1]; omega))
  obtain ⟨v4,e4,l4⟩ := returned (extend v3 (core.num.I64.to_le_bytes r.addend).to_slice
    (by simp [l3,l2,l1]; omega))
  refine ⟨v4,?_,?_⟩
  · unfold word at e2
    simp [encode_loop.body,nextItem s i r rs tail,e1,lift,e2,e3,e4]
  · simp [l4,l3,l2,l1,record]

theorem rows (s : Slice Reloc) (i : Nat) (rs : List Reloc) (tail : s.val.drop i = rs)
    (out : Data) (space : out.val.length + 21 * rs.length ≤ Std.Usize.max) :
    encode_loop ⟨s,i⟩ out ⦃ v => v.val = out.val ++ packed rs ⦄ := by
  induction rs generalizing i out with
  | nil =>
    unfold encode_loop
    rw [loop.eq_1]
    simp [encode_loop.body,exhausted s i tail,packed]
  | cons r rs ih =>
    simp only [List.length_cons] at space
    obtain ⟨v,step,eq⟩ := append s i r rs tail out (by omega)
    have rest : s.val.drop (i+1) = rs := by rw [← List.drop_drop,tail]; rfl
    obtain ⟨y,run,ys⟩ := returned (ih (i+1) rest v (by simp [eq]; omega))
    unfold encode_loop at run ⊢
    rw [loop.eq_1]
    simp [step,run,ys,eq,packed]

theorem written (body : Bytes) (rs : Slice Reloc)
    (space : 16 + body.val.length + 21 * rs.val.length ≤ Std.Usize.max) :
    encode body rs ⦃ v => v.val = wire body rs ⦄ := by
  simp only [encode,lift,bind_ok]
  apply WP.spec_bind (alloc.slice.Slice.to_vec_spec _ _ (by intros; rfl))
  intro v hv
  have ev : v.val = (word body.len).val := by
    simpa [word,Array.to_slice,Vec.val] using congrArg Slice.val hv.symm
  apply WP.spec_bind (extend v body (by simp [ev]; omega))
  intro w ew
  apply WP.spec_bind (extend w _ (by simp [ew,ev]; omega))
  intro u eu
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  apply WP.spec_mono (rows rs 0 rs.val rfl u (by simp [eu,ew,ev]; omega))
  intro result eq
  simp [eq,eu,ew,ev,wire,word]

#print axioms written

end Wasm.Patch
