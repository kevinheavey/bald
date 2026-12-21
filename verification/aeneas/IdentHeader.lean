import IdentFields

/-! The outer length includes both the name and the variable-width
inner length. Both possible failures precede the first push. -/
open Aeneas Aeneas.Std Result ident Wasm.Wire alloc.vec
open core.convert.num.ptr_try_from_impls
namespace Wasm.Identifier

theorem narrow (n : Std.Usize) (h : n.val < 2^32) :
    ∃ x, TryFromU32Usize.try_from n = ok (.Ok x) ∧ x.val = n.val := by
  have small : n.val ≤ UScalar.max .U32 := by scalar_tac
  refine ⟨UScalar.cast .U32 n,?_,?_⟩
  · rw [TryFromU32Usize.try_from,core.num.tryFromUScalar,ite_eq_left small]
  · rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h

theorem tooWide (n : Std.Usize) (h : ¬ n.val < 2^32) :
    TryFromU32Usize.try_from n = ok (.Err ()) := by
  have large : ¬ n.val ≤ UScalar.max .U32 := by scalar_tac
  rw [TryFromU32Usize.try_from,core.num.tryFromUScalar,ite_eq_right large]

theorem render (v : Buffer) (size : Std.Usize)
    (room : payload size.val < 2^32 → v.val.length + (header size.val).length ≤ Std.Usize.max) :
    if payload size.val < 2^32 then
      ∃ w, write_header v size = ok (some (),w) ∧ w.val = v.val ++ header size.val
    else write_header v size = ok (none,v) := by
  by_cases small : size.val < 2^32
  · obtain ⟨n,convert,eq⟩ := narrow size small
    obtain ⟨a,i,s,code,len,field,data⟩ := encoded n
    obtain ⟨m,step,val⟩ := overhead i (by rw [len]; exact short32 _)
    have sum : n.val + (UScalar.cast .U32 m).val = payload size.val := by
      simp only [payload,val,len,eq,Nat.add_assoc]
    have checked := Std.U32.checked_add_bv_spec n (UScalar.cast .U32 m)
    cases add : Std.U32.checked_add n (UScalar.cast .U32 m) with
    | none =>
      rw [add] at checked
      have bad : ¬ payload size.val < 2^32 := by scalar_tac
      simp only [ite_eq_right bad,write_header,convert,bind_ok,core.result.Result.ok,
        core.option.Try.branch,code,uncurry,nameLen,step,lift,add,core.option.FromResidual.from_residual]
    | some p =>
      rw [add] at checked
      have good : payload size.val < 2^32 := by scalar_tac
      have hp : p.val = payload size.val := by scalar_tac
      rw [ite_eq_left good]
      obtain ⟨b,j,t,outer,_,field',data'⟩ := encoded p
      rw [hp] at data'
      rw [eq] at data
      specialize room good
      simp only [header,List.length_cons,List.length_append] at room
      obtain ⟨v₁,h₁,e₁⟩ := returned (Vec.push_spec v 0#u8 (by omega))
      obtain ⟨v₂,h₂,e₂⟩ := extend v₁ t (by rw [e₁,data'];simp;omega)
      obtain ⟨v₃,h₃,e₃⟩ := extend v₂ SECTION_NAME (by rw [e₂,e₁,data',named];simp;omega)
      obtain ⟨v₄,h₄,e₄⟩ := extend v₃ s (by rw [e₃,e₂,e₁,data',data,named];simp;omega)
      unfold prefixOf at field field'
      refine ⟨v₄,?_,by simp [e₄,e₃,e₂,e₁,data',data,named,header]⟩
      simp only [write_header,convert,bind_ok,core.result.Result.ok,core.option.Try.branch,
        code,uncurry,nameLen,step,lift,add,outer,h₁,field',h₂,h₃,field,h₄]
  · have bad : ¬ payload size.val < 2^32 := by unfold payload;omega
    simp only [ite_eq_right bad,write_header,tooWide size small,bind_ok,
      core.result.Result.ok,core.option.Try.branch,core.option.FromResidual.from_residual]

#print axioms render

end Wasm.Identifier
