import WireWrite

open Aeneas Aeneas.Std Result wire wire.bald_binary_write
namespace Wasm.Wire

/-- Any prefix is preserved. Only space for the actual encoding is needed. -/
theorem write (v : Buffer) (n : Std.U64)
    (room : v.val.length + (leb n.val).length ≤ Std.Usize.max) :
    Appends v (leb n.val) (write_uleb128 v n) := by
  obtain ⟨w,r,step,lo,eq⟩ := pending v n room
  have left := congrArg List.length eq
  rw [List.length_append,List.length_append] at left
  by_cases long : r ≥ 128#u64
  · have big : 128 ≤ r.val := long
    have last : (shift r 7).val < 128 := by rw [shiftVal]; omega
    have digits : leb r.val = [part r.val true,part (shift r 7).val false] := by
      rw [leb,ite_eq_right (by omega),leb,ite_eq_left (by omega),shiftVal]
      rfl
    rw [digits] at eq left
    obtain ⟨u,endPair,data⟩ := two w (part r.val true) (part (shift r 7).val false)
      (by simp at left; omega)
    refine ⟨u,?_,data.trans eq⟩
    simp only [write_uleb128,step,bind_ok,uncurry,ite_eq_left long,cut,lift,
      marked,bare _ last,endPair]
  · have small : r.val < 128 := by simpa using long
    have digits : leb r.val = [part r.val false] := by rw [leb,ite_eq_left small]
    rw [digits] at eq left
    obtain ⟨u,endByte,data⟩ := push w (part r.val false) (by simp at left; omega)
    refine ⟨u,?_,data.trans eq⟩
    simp only [write_uleb128,step,bind_ok,uncurry,ite_eq_right long,lift,bare _ small,endByte]

theorem index (v : Buffer) (n : Std.U32)
    (room : v.val.length + (leb n.val).length ≤ Std.Usize.max) :
    Appends v (leb n.val) (uint v n) := by
  have eq : (core.convert.num.FromU64U32.from n).val = n.val :=
    BitVec.toNat_setWidth_of_le (by decide)
  simp only [uint,lift,bind_ok]
  rw [← eq] at room ⊢
  exact write _ _ room

#print axioms write
#print axioms index

end Wasm.Wire
