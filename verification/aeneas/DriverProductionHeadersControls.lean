import DriverProductionHeadersOpen

/-! Damage a file after the final writer, or substitute another layout
for the reader. Neither test depends on a particular input object. -/
namespace LinkReference.Equivalence.DriverProductionHeaders
open Relr.Elf SystemLink.Meaning

set_option maxHeartbeats 1000000 in
theorem machineOfOpen {b : ByteArray} {startup f} (ok : File.open b startup = .ok f) :
    number b 18 2 = 62 := by
  unfold File.open at ok
  split at ok
  · rename_i v read
    unfold SystemLink.View.read at read
    obtain ⟨_,parsed,_⟩ := CoreLink.bind_ok.mp read
    obtain ⟨_,guard_,_⟩ := CoreLink.bind_ok.mp parsed
    have check := CoreLink.require_ok.mp guard_
    simp only [Bool.and_eq_true,beq_iff_eq] at check
    exact check.1.2
  · contradiction

/-- One late store changes the low machine byte to 255. The real opener
rejects it for every startup range, even though the size is unchanged. -/
theorem corruptMachine {b : ByteArray} (fits : 64 ≤ b.size) (startup) :
    let damaged := LinkRoutes.store b (18,255)
    damaged.size = b.size ∧ ¬DriverOpenStatic.Fields damaged ∧
      ∀ f, File.open damaged startup ≠ .ok f := by
  let damaged := LinkRoutes.store b (18,255)
  have size : damaged.size = b.size := Array.size_setIfInBounds
  have room : 18 < b.data.size := Nat.lt_of_lt_of_le (by decide : 18 < 64)
    fits
  have byte : bytes damaged 18 = 255 := by
    rw [bytes,dite_eq_left (show 18 < damaged.size by rw [size]; exact room)]
    change ((b.data.setIfInBounds 18 255)[18]'(by simpa using room)).toNat = _
    rw [Array.getElem_setIfInBounds room,ite_eq_left rfl]
    rfl
  have wrong : number damaged 18 2 ≠ 62 := by
    change bytes damaged 18 + 256 * (bytes damaged 19 + 256 * 0) ≠ 62
    rw [byte]
    omega
  exact ⟨size,fun h => wrong h.machine,fun _ ok => wrong (machineOfOpen ok)⟩

/-- A different LOAD order cannot describe the same bytes. -/
theorem swapped {a b} (read : Readback a b) {p q rest} (different : p ≠ q)
    (rows : a.loads = p :: q :: rest) :
    (loads b).filter (·.segment.kind == 1) ≠ q :: p :: rest := by
  rw [read.table.loaded,rows]
  exact fun eq => different (List.cons.inj eq).1

#print axioms machineOfOpen
#print axioms corruptMachine
#print axioms swapped
end LinkReference.Equivalence.DriverProductionHeaders
