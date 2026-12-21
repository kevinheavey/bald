import WireFlags

/-! The complete memory type is proved at the byte level, including
two independent full-width page counts and the zero page exponent. -/
open Aeneas Aeneas.Std Result wire wire.bald_wasm_memory_policy
namespace Wasm.Wire

def maxBytes : Option Std.U64 → Bytes
  | none => []
  | some n => leb n.val

def pageBytes (custom : Bool) : Bytes := if custom then [0#u8] else []

def memory (m : MemoryType) : Bytes :=
  leb (flags m).val ++ leb m.initial.val ++ maxBytes (limit m.growth) ++ pageBytes (explicit m.page)

theorem maximum (v : Buffer) (arg : Option Std.U64)
    (room : v.val.length + (maxBytes arg).length ≤ Std.Usize.max) :
    Appends v (maxBytes arg) (putMax v arg) := by
  cases arg with
  | none => exact ⟨v,rfl,by simp [maxBytes]⟩
  | some n => exact write v n room

theorem exponent (v : Buffer) (custom : Bool)
    (room : v.val.length + (pageBytes custom).length ≤ Std.Usize.max) :
    Appends v (pageBytes custom) (putPage v custom) := by
  cases custom with
  | false => exact ⟨v,rfl,by simp [pageBytes]⟩
  | true =>
    have zero : leb (0#u32).val = [0#u8] := by rw [leb];rfl
    simp only [putPage,pageBytes,ite_true] at room ⊢
    rw [← zero] at room ⊢
    exact index v 0#u32 room

theorem memoryType (v : Buffer) (m : MemoryType)
    (room : v.val.length + (memory m).length ≤ Std.Usize.max) :
    Appends v (memory m) (memory_type v m) := by
  simp only [memory,List.length_append] at room
  obtain ⟨w,header,first⟩ := index v (flags m) (by omega)
  obtain ⟨x,initial,second⟩ := write w m.initial (by rw [first,List.length_append];omega)
  obtain ⟨y,high,third⟩ := maximum x (limit m.growth)
    (by simp only [second,first,List.length_append];omega)
  obtain ⟨z,page,last⟩ := exponent y (explicit m.page)
    (by simp only [third,second,first,List.length_append];omega)
  exact ⟨z,by simp [order,fields,header,initial,high,page],by
    simp [memory,last,third,second,first]⟩

theorem memoryBound (m : MemoryType) : (memory m).length ≤ 22 := by
  have page : (pageBytes (explicit m.page)).length ≤ 1 := by
    unfold pageBytes;split <;> simp
  have bound : (maxBytes (limit m.growth)).length ≤ 10 := by
    cases limit m.growth with
    | none => decide
    | some n => exact short64 n
  have := short64 m.initial
  simp only [memory,List.length_append,single]
  omega

#print axioms maximum
#print axioms exponent
#print axioms memoryType
#print axioms memoryBound

end Wasm.Wire
