import LimitWire

/-! The 22-byte upper bound is attained. Both page counts use nine
continuation bytes followed by the high bit of the u64 count. -/
open Aeneas Aeneas.Std Result limits
namespace Wasm.Limits

def last : LimitErrors :=
  ⟨⟨.Byte,0#u64,none,.Fixed⟩,18446744073709551615#u64,true,true,false⟩

def lastCount : Wire.Bytes := List.replicate 9 255#u8 ++ [1#u8]

theorem lastBytes : Wire.leb 18446744073709551615 = lastCount := by
  iterate 9 rw [Wire.leb,ite_eq_right (by decide)]
  rw [Wire.leb,ite_eq_left (by decide)]
  rfl

theorem longest :
    let bytes := [15#u8] ++ lastCount ++ lastCount ++ [0#u8]
    bytes.length = 22 ∧
    ∀ v : Wire.Buffer, v.val.length + 22 ≤ Std.Usize.max →
    ∃ m, MemoryConfig.limits last.config last.heap_base true true false = ok (.Ok m) ∧
      Wire.Appends v bytes (wire.memory_type v (toWire m)) := by
  have fit : Fits last := by
    constructor
    · rfl
    · exact .inl rfl
    · intro n h
      contradiction
    · exact Nat.le_refl _
    · intro n h
      contradiction
    · intro n h
      change some 18446744073709551615 = some n at h
      exact le_of_eq (Option.some.inj h)
  have bytes : payload last = [15#u8] ++ lastCount ++ lastCount ++ [0#u8] := by
    change Wire.leb 15 ++ Wire.leb 18446744073709551615 ++ Wire.leb 18446744073709551615 ++
      [0#u8] = _
    rw [lastBytes,Wire.leb,ite_eq_left (by decide)]
    rfl
  refine ⟨rfl,fun v room => ?_⟩
  obtain ⟨m,ok,run,_⟩ := encodedLayout last fit v (by rw [bytes];exact room)
  rw [bytes] at run
  exact ⟨m,ok,run⟩

#print axioms longest
end Wasm.Limits
