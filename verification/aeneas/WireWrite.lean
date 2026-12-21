import Wire
import WireBits

/-! Each iteration appends two marked digits. The concatenation of the
buffer and the encoding still due is invariant. -/
open Aeneas Aeneas.Std Result wire wire.bald_binary_write
namespace Wasm.Wire

def Appends (v : Buffer) (xs : Bytes) (action : Result Buffer) : Prop :=
  ∃ w, action = ok w ∧ w.val = v.val ++ xs

theorem returned {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

theorem push (v : Buffer) (b : Std.U8) (room : v.val.length < Std.Usize.max) :
    Appends v [b] (alloc.vec.Vec.push v b) :=
  returned (alloc.vec.Vec.push_spec _ _ room)

theorem two (v : Buffer) (a b : Std.U8) (room : v.val.length + 2 ≤ Std.Usize.max) :
    Appends v [a,b] (alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v
      (Std.Array.make 2#usize [a,b]).to_slice) :=
  returned (alloc.vec.Vec.extend_from_slice_spec _ _ _ (fun _ _ => rfl) room)

theorem pending (v : Buffer) (n : Std.U64)
    (room : v.val.length + (leb n.val).length ≤ Std.Usize.max) :
    ∃ w r, write_uleb128_loop v n = ok (w,r) ∧ r.val < 16384 ∧
      w.val ++ leb r.val = v.val ++ leb n.val := by
  rw [write_uleb128_loop,loop.eq_def]
  by_cases large : n ≥ 16384#u64
  · have big : 16384 ≤ n.val := large
    have wireEq := pair n.val big
    rw [wireEq,List.length_cons,List.length_cons] at room
    obtain ⟨u,add,data⟩ := two v (part n.val true) (part (n.val / 128) true) (by omega)
    have rest : (shift n 14).val = n.val / 16384 := shiftVal n 14
    obtain ⟨w,r,next,lo,eq⟩ := pending u (shift n 14) (by
      rw [rest,data,List.length_append]; simp; omega)
    unfold write_uleb128_loop at next
    refine ⟨w,r,?_,lo,?_⟩
    · have seven : (shift n 7).val = n.val / 128 := shiftVal n 7
      simpa only [write_uleb128_loop.body,threshold,bind_ok,ite_eq_left large,cut,
        advance,lift,marked,seven,add] using next
    · rw [eq,rest,data,wireEq,List.append_assoc]
      rfl
  · refine ⟨v,n,?_,by simp at large; exact large,rfl⟩
    simp only [write_uleb128_loop.body,liftedThreshold,bind_ok,ite_eq_right large]
termination_by n.val
decreasing_by omega

#print axioms pending

end Wasm.Wire
