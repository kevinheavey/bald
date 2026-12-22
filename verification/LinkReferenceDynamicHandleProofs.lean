import LinkReferenceDynamicExecTlsProofs

/-! C++ registration passes the address of the image's private handle.
Reserving it leaves the original section contents in place. -/
namespace LinkReference.Dynamic
open Relr.Elf Relr.Dynamic Relr.Dynamic.PltX86

namespace Batch.Handle

theorem reserved (g : Group) (size : g.piece.content.length = g.piece.sec.size) (m : Map) :
    let n := offset g
    let out := extend g
    g.piece.sec.size ≤ n ∧ n % 8 = 0 ∧ out.piece.sec.size = n+8 ∧
    out.piece.content.take g.piece.sec.size = g.piece.content ∧
    out.piece.content.drop n = List.replicate 8 0 ∧
    out.bases m = g.bases m ∧
    (definition g).value = n ∧ (definition g).other = 2 ∧
    (pointer g).site m = address m n ∧ (pointer g).value m = address m n := by
  have lt : g.piece.sec.size ≤ offset g := by unfold offset alignTo; omega
  refine ⟨lt,by unfold offset alignTo; omega,rfl,?_,?_,rfl,rfl,rfl,rfl,rfl⟩
  · simp [extend,← size]
  · simp only [extend,List.drop_append,List.nil_append,List.drop_eq_nil_of_le (by omega : g.piece.content.length ≤ offset g),
      List.drop_replicate]
    congr 1
    omega

end Batch.Handle

end LinkReference.Dynamic
