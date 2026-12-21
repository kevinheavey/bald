import IdentHeader

open Aeneas Aeneas.Std Result ident Wasm.Wire
namespace Wasm.Identifier

/-- A header alone takes at most twenty bytes, even with two full
five-byte lengths. If the size is unrepresentable no space is needed. -/
theorem sizeBound (size : Std.Usize) (fits : payload size.val < 2^32) :
    (header size.val).length ≤ 20 := by
  have small : size.val < 2^32 := by unfold payload at fits; omega
  let n : Std.U32 := UScalar.ofNatCore _ small
  let p : Std.U32 := UScalar.ofNatCore _ fits
  have eq : n.val = size.val := UScalar.ofNatCore_val_eq _
  rw [← eq]
  apply headerSize _ p
  rw [eq]
  exact UScalar.ofNatCore_val_eq _

theorem appendId (v : Buffer) (s : Slice Std.U8)
    (room : payload s.val.length < 2^32 →
      v.val.length + (header s.val.length).length + s.val.length ≤ Std.Usize.max) :
    if payload s.val.length < 2^32 then
      ∃ w, append_section v s = ok (some (),w) ∧
        w.val = v.val ++ header s.val.length ++ s.val
    else append_section v s = ok (none,v) := by
  have len : (Slice.len s).val = s.val.length := by simp
  have step := render v (Slice.len s) (by rw [len];intro h;specialize room h;omega)
  rw [len] at step
  by_cases h : payload s.val.length < 2^32
  · rw [ite_eq_left h] at step ⊢
    obtain ⟨t,pushed,data⟩ := step
    obtain ⟨w,write,eq⟩ := extend t s (by rw [data,List.length_append];exact room h)
    refine ⟨w,?_,by rw [eq,data]⟩
    simp only [append_section,pushed,bind_ok,uncurry,core.option.Try.branch,write]
  · rw [ite_eq_right h] at step ⊢
    simp only [append_section,step,bind_ok,uncurry,core.option.Try.branch,
      core.option.FromResidual.from_residual]

#print axioms sizeBound
#print axioms appendId

end Wasm.Identifier
