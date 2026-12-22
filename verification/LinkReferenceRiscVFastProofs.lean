import LinkReferenceRiscVFast
import LinkReferenceRiscVProgress

/-! The widening pass stops at a genuine fixed point. Its measure
does not count padding, which can grow as instructions shrink. -/
namespace LinkReference.RiscV.Fast
open Arch LinkObjects LinkPlan Relr.Elf

theorem settled {j rs es final} (positive : Saves es) (ok : widenAll j rs es = .ok final) :
    Saves final ∧ saving final ≤ saving es ∧
    ∃ edits placed, padding j rs final = .ok edits ∧ resize edits j = .ok placed ∧
      step j placed edits final = final := by
  induction es using widenAll.induct j with
  | case1 es ih =>
    rw [widenAll] at ok
    obtain ⟨edits,pads,ok⟩ := bind_read ok
    obtain ⟨placed,placedOK,ok⟩ := bind_read ok
    obtain ⟨pos,stable⟩ := progress j placed edits positive
    dsimp only at ok
    split at ok
    · rename_i lt
      obtain ⟨good,size,done⟩ := ih edits placed lt pos ok
      exact ⟨good,Nat.le_trans size (Nat.le_of_lt lt),done⟩
    rename_i stop
    cases ok
    exact ⟨positive,Nat.le_refl _,edits,placed,pads,placedOK,stable.resolve_right stop⟩

/-- A bound on movement of both endpoints rules out a short encoding
only when the whole interval misses its signed range. -/
theorem unreachable (d : Int) (room src dest limit : Nat) (s : src ≤ room) (t : dest ≤ room)
    (outside : d - room ≥ limit ∨ d + room < -(limit : Int)) :
    ¬ (-(limit : Int) ≤ d - dest + src ∧ d - dest + src < limit) := by
  omega

end LinkReference.RiscV.Fast
