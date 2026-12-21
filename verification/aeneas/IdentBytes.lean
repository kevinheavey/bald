import IdentGroups
import OverflowMode

open Aeneas Aeneas.Std Result ident Wasm.Wire OverflowMode
namespace Wasm.Identifier

theorem encoding (x : Std.U32) :
    ∃ a n, uint_bytes x = ok (a,n) ∧ n.val = (leb x.val).length ∧
      a.val.take n.val = leb x.val := by
  by_cases small : x < 128#u32
  · have h : x.val < 128 := small
    simp only [uint_bytes,ite_eq_left small,lift,bind_ok]
    refine ⟨_,_,rfl,?_,?_⟩
    · rw [leb,ite_eq_left h];rfl
    · rw [leb,ite_eq_left h,withoutFlag x h];rfl
  obtain ⟨n,hc,size⟩ := count x
  have pos := nonempty x.val
  obtain ⟨i,minus,idx,_⟩ := returned (UScalar.sub_spec (x := n) (y := 1#usize) (by scalar_tac))
  have pred : i.val + 1 = (leb x.val).length := by scalar_tac
  obtain ⟨a,write,digits⟩ := patch x i pred
  refine ⟨a,n,?_,size,by rw [size,digits]⟩
  have last : (shifted x 28).val < 128 := by
    have h : x.val < 2^32 := x.bv.isLt
    rw [value]
    omega
  simp only [uint_bytes,ite_eq_right small,hc,lift,bind_ok,shift7,shift14,shift21,shift28,
    withFlag,withoutFlag _ last,value,subSize minus]
  have done : (do
    let o ← patched (groups x.val) i
    ok (o,n)) = ok (a,n) := by simp only [write,bind_ok]
  simp only [patched,Aeneas.Std.bind_assoc] at done
  exact done

#print axioms encoding

end Wasm.Identifier
