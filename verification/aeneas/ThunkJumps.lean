import FastThunks
import ThunkFields

/-! **The thunks of imports jump through their slots.** What `FastThunks` says of the bytes is what the claim about PE links wants of a jump. -/
open Aeneas Aeneas.Std
open PeLink.Tables (leBytes)
open PeLink.Meaning (Output Coded)
open DelayStore (Fills near)
open DelayArm64 (page adrp)
open FastThunks ThunkFields
namespace ThunkJumps

/-- A jump on x64. -/
theorem amd64_jumps {x : Output} {a slot : Nat} (sound : PeLink.Sound x.bytes x.view) (machine : x.view.machine = .x64) (fills : Fills near (a+2) slot 0)
    (small : slot < 2^31) (h : Coded x a (amd64Bytes a slot)) : x.through a = some slot := by
  have field := near_ok fills (by omega)
  exact PeLink.Meaning.through_x64 sound machine h field.1 (by rw [field.2]; push_cast; omega)

/-- A jump on i386. The field has a base relocation if the image can move. -/
theorem i386_jumps {x : Output} {a slot : Nat} {w : Std.U32} (sound : PeLink.Sound x.bytes x.view) (machine : x.view.machine = .i386) (is : w.val = x.view.base+slot)
    (moves : x.view.fixed = true ∨ x.relocations.contains (a+2) = true) (h : Coded x a (jump ++ leBytes 4 w.val)) : x.through a = some slot := by
  rw [is] at h
  exact PeLink.Meaning.through_i386 sound machine h (by have := w.hmax; rw [← is]; exact this) moves

/-- A jump on ARM64. -/
theorem arm64_jumps {x : Output} {a slot : Nat} (sound : PeLink.Sound x.bytes x.view) (machine : x.view.machine = .arm64) (base : x.view.base%4096 = 0)
    (fills : Fills page a slot (adrp 16) ∧ Fills FastThunks.access (a+4) slot (FastThunks.load 16)) (small : slot < 2^31)
    (h : Coded x a (arm64Bytes a slot)) : x.through a = some slot := by
  have one := page_ok (.inr (.inr (.inl rfl))) fills.1 (by omega)
  have two := access_ok fills.2 (by omega)
  exact PeLink.Meaning.through_arm64 sound machine h ⟨one.1,two.1⟩ base one.2.1 two.2.1 one.2.2 two.2.2

#print axioms amd64_jumps
#print axioms i386_jumps
#print axioms arm64_jumps
end ThunkJumps
