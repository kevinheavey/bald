import Extent
import WasmArithmetic

/-! Account for the custom section header and its actual UTF-8 name. -/
open Aeneas Aeneas.Std Result extent
namespace Wasm.Room

theorem framing : FRAMING = ok 16#usize := by
  obtain ⟨a,first,ha⟩ := result (Std.Usize.add_spec (x := 1#usize) (y := 5#usize) (by scalar_tac))
  obtain ⟨b,second,hb⟩ := result (Std.Usize.add_spec (x := a) (y := 1#usize) (by scalar_tac))
  obtain ⟨n,len,hn⟩ := result (core.str.Str.len_spec NAME)
  have nine : (Slice.val NAME).length = 9 := by
    rw [NAME]
    simp only [toStr,Slice.from_val,List.length_map,Aeneas.Std.ByteArray.length_toList]
    decide +kernel
  rw [nine] at hn
  obtain ⟨c,last,hc⟩ := result (Std.Usize.add_spec (x := b) (y := n) (by scalar_tac))
  simp only [FRAMING,first,second,len,last,bind_ok]
  exact congrArg ok (UScalar.eq_of_val_eq (by scalar_tac))

#print axioms framing
end Wasm.Room
