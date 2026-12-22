import LinkReferenceAArch64Interior
import LinkReferenceRiscVInterior
import LinkReferenceArchProofs

/-! The local branch distance is independent of the section size.
Both targets preserve raw displacements on the same side of a cut. -/
namespace LinkReference

theorem Arch.Interior.Gap.distance (g : Arch.Interior.Gap) (id a b : Nat)
    (same : g.cut ≤ a ↔ g.cut ≤ b) :
    (g.move id a : Int) - g.move id b = (a : Int) - b := by
  simp only [Arch.Interior.Gap.move,same]
  split <;> omega

namespace AArch64.Interior

theorem nearby (cut n : Nat) (aligned : cut%4 = 0) (room : 32 ≤ n)
    (multiple : n%8 = 0) (jump : Bool) :
    let pc := cut+n
    let stop := pc/8*8
    let a := island (leadingStart stop jump) true jump
    cut+4 ≤ a.first ∧ a.stop ≤ pc ∧ a.offset % 4 = 0 ∧ pc - a.offset ≤ 20 := by
  cases jump <;> simp [island,leadingStart,Island.stop] <;> omega

theorem sequential {n inst : Nat} (cut : Nat) (ok : branch 5 n = .ok inst) :
    inst / 67108864 = 5 ∧ (cut : Int) + branchDelta inst = ↑(cut+n) := by
  obtain ⟨opcode,delta⟩ := branch_read ok
  exact ⟨opcode,by omega⟩

end AArch64.Interior
end LinkReference
