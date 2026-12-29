import DriverImageGrowthWriter

/-! Mutate a physical row, not the reference program. -/
namespace LinkReference.Equivalence.DriverImageGrowth.Controls
open DriverPositiveExample
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def caller := filled 8 [(1,4294967295,0),(3,4294967294,0),(4,4294967293,0)]
private def provider := filled 6 [(1,4294967295,8),(2,4294967294,1),(3,4294967293,0)]

theorem kept (a b c : Nat) :
    PC.program.allows (added [caller,provider]) = true ∧
    (occupied [caller,provider]).mapM (resolve [a,b,c]) =
      some [((0,1),a),((0,3),b),((0,4),c),((1,1),a+8),((1,2),b+1),((1,3),c)] := by
  have h := serialRows (ts := [caller,provider]) (rooms := [a,b,c])
    (x := a) (y := b) (z := c) (tail := []) rfl rfl
  exact ⟨h.1.growth.1,h.2⟩

/-- A relocation header is not a section of the selected program.
The new row aliases the text address, so a check by address would miss it. -/
theorem rela :
    PC.program.allows (added [caller.set 2 (4294967295,0),provider]) = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have wrong := (permitted _).mp ok 0 _ rfl 2 (4294967295,0) rfl (by decide)
  rw [DriverNoGrowPair.positions] at wrong
  simp at wrong

theorem third (tag : Nat) (live : tag ≠ 0) :
    PC.program.allows (added [caller,provider,[(tag,0)]]) = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have wrong := (permitted _).mp ok 2 _ rfl 0 (tag,0) rfl live
  rw [DriverNoGrowPair.positions] at wrong
  simp at wrong

theorem noRoom (x y : Nat) :
    (occupied [caller,provider]).mapM (resolve [x,y]) = none := by rfl

theorem name (a : Assignment) (endAddr : Nat) :
    let w := install {a with names := [("_end",endAddr)]} []
    w.edge["_end"]? = some endAddr ∧ w.base.size = 0 := by
  exact ⟨named (a := {a with names := [("_end",endAddr)]}) (by simp) (by simp) [],rfl⟩

#print axioms kept
#print axioms rela
#print axioms third
#print axioms noRoom
#print axioms name
end LinkReference.Equivalence.DriverImageGrowth.Controls
