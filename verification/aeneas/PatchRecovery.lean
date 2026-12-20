import PatchFrame

/-! Every byte in a patch is accounted for. A partial last row and
either direction of a count disagreement fail before row decoding. -/
open Aeneas Aeneas.Std Result patch alloc.vec
namespace Wasm.Patch

theorem dimensions (b : Data) (n : Std.Usize) (s : Bytes) :
    consume b n s =
    if s.val.length = 21 * n.val then
      (do let (blocks,_) ← core.slice.Slice.as_chunks 21#usize s
          let iter ← SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter blocks
          decode_loop iter b (Vec.new Reloc))
    else ok none := by
  obtain ⟨count,div,quotient⟩ := UScalar.div_spec s.len (y := 21#usize) (by simp)
  obtain ⟨extra,mod,remainder⟩ := returned (UScalar.rem_spec s.len (y := 21#usize) (by simp))
  simp at quotient remainder
  simp only [consume,div,mod,bind_ok]
  by_cases correct : count = n
  · subst count
    by_cases aligned : extra = 0#usize
    · have zero : extra.val = 0 := by simp [aligned]
      simp [aligned,show s.val.length = 21 * n.val by omega]
    · have nz : extra.val ≠ 0 := fun eq => aligned (UScalar.eq_of_val_eq (by simpa using eq))
      simp [aligned,show s.val.length ≠ 21 * n.val by omega]
  · have ne : count.val ≠ n.val := fun eq => correct (UScalar.eq_of_val_eq eq)
    simp [correct,show s.val.length ≠ 21 * n.val by omega]

theorem malformed (s body : Bytes) (n : Std.Usize) (rest : Bytes)
    (eq : s.val = frame body n rest.val) (bad : rest.val.length ≠ 21 * n.val) : decode s = ok none := by
  obtain ⟨b,_,run⟩ := separate s body n rest eq
  rw [run,dimensions,ite_eq_right bad]

theorem recover (s body : Bytes) (rs : Slice Reloc) (eq : s.val = wire body rs) :
    decode s ⦃ r => observe r = accepted body.val rs.val ⦄ := by
  have cap := Slice.length_ineq s
  rw [eq,wireLength] at cap
  let t := Slice.from (packed rs.val) (by rw [packedLength]; omega)
  have contents : t.val = packed rs.val := by simp [t]
  obtain ⟨b,eb,run⟩ := separate s body rs.len t (by rw [contents]; exact eq)
  have fits : t.val.length = 21 * rs.len.val := by simp [contents,packedLength]
  rw [run,dimensions,ite_eq_left fits,← eb]
  exact records t b rs contents

/-- WAS7. Both directions of the body and field checks for every record,
including an arbitrary signed addend and arbitrary intervening bytes. -/
theorem roundTrip (body : Bytes) (rs : Slice Reloc)
    (room : 16 + body.val.length + 21 * rs.val.length ≤ Std.Usize.max) :
    ∃ v, encode body rs = ok v ∧ v.val = wire body rs ∧
      v.val.length = 16 + body.val.length + 21 * rs.val.length ∧
      ∃ result, decode v.slice = ok result ∧ observe result = accepted body.val rs.val := by
  obtain ⟨v,run,eq⟩ := returned (written body rs room)
  exact ⟨v,run,eq,by rw [eq,wireLength],returned (recover v.slice body rs eq)⟩

#print axioms dimensions
#print axioms malformed
#print axioms recover
#print axioms roundTrip

end Wasm.Patch
