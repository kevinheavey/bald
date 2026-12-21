import WidthRead

open Aeneas Aeneas.Std Result width
namespace Wasm.Width

theorem byte (r : Reader) (b : Std.U8) (xs : Octets) (head : Rest r (b::xs)) :
    ∃ s, r.byte = ok (.Ok b,s) ∧ Rest s xs := by
  obtain ⟨v,s,run,eq,rest⟩ := chunk r 1#usize [b] xs head rfl
  have at0 : v.index_usize 0#usize = ok b := by
    obtain ⟨x,h,x0⟩ := returned (Slice.index_usize_spec v 0#usize (by simp [eq]))
    have first : v.val[0]? = some b := by simp [eq]
    have xb : x = b := by
      rw [x0]
      exact (List.getElem?_eq_some_iff.mp first).choose_spec
    exact xb ▸ h
  refine ⟨s,?_,rest⟩
  simp only [Reader.byte,run,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,at0]

theorem blob (r : Reader) (n : Std.U8) (row xs : Octets)
    (head : Rest r (n :: row ++ xs)) (size : n.val = row.length) (short : n.val < 128) :
    ∃ (v : Bytes) (s : Reader), r.blob = ok (.Ok v,s) ∧ v.val = row ∧ Rest s xs := by
  obtain ⟨k,z,len,eq,tail⟩ := small r n (row ++ xs) head short
  have nk : (UScalar.cast .Usize k).val = row.length := by
    rw [UScalar.cast_val_eq,eq,Nat.mod_eq_of_lt (by scalar_tac),size]
  obtain ⟨v,s,part,vv,rest⟩ := chunk z (UScalar.cast .Usize k) row xs tail nk
  exact ⟨v,s,by simp only [Reader.blob,len,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
    lift,part],vv,rest⟩

#print axioms byte
#print axioms blob

end Wasm.Width
