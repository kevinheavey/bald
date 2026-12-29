import DriverPairGrowth

namespace LinkReference.Equivalence.DriverPairGrowth.Controls
open SystemLink.Meaning DriverPositiveExample DriverImageGrowth

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def caller := DriverImageGrowth.filled 8 [(1,4294967295,0),(3,4294967294,0),(4,4294967293,0)]
private def provider := DriverImageGrowth.filled 6 [(1,4294967295,8),(2,4294967294,1),(3,4294967293,0)]
private def rooms := [4096,8192,8200]
private def rows : List (Section × Nat) :=
  [((0,1),4096),((0,3),8192),((0,4),8200),((1,1),4104),((1,2),8193),((1,3),8200)]

theorem valid (f : File) :
    let ts := [caller,provider]
    (occupied ts).mapM (resolve rooms) = some rows ∧
    (Case.mk (PC.program.grown (added ts)) (install ⟨rooms,[],{}⟩ rows) f).walked = true := by
  have h := serialRows (ts := [caller,provider]) (rooms := rooms)
    (x := 4096) (y := 8192) (z := 8200) (tail := []) rfl rfl
  exact ⟨h.2,DriverImageWalked.ofAbsent (DriverImageWalked.absent h.1.growth.1) _ f⟩

/-- A seventh row aliases the two zero-sized BSS contributions. Address
decoding succeeds and checking the original atoms still passes. Only
the actual additional list exposes the unselected provider slot. -/
theorem aliasRejected (f : File) :
    let ts := [caller,provider.set 4 (4294967293,0)]
    let more := rows ++ [((1,4),8200)]
    (occupied ts).mapM (resolve rooms) = some more ∧
    (Case.mk PC.program (install ⟨rooms,[],{}⟩ more) f).walked = true ∧
    (1,4) ∈ added ts ∧ PC.program.allows (added ts) = false ∧ ¬ FromStores ts := by
  intro ts more
  have trace := serialRows (ts := [caller,provider]) (rooms := rooms)
    (x := 4096) (y := 8192) (z := 8200) (tail := []) rfl rfl
  have absent := DriverImageWalked.absent trace.1.growth.1
  rw [trace.1.growth.2] at absent
  have unknown : (1,4) ∉ PC.program.sections := by
    rw [DriverNoGrowPair.survives,DriverNoGrowPair.positions]
    decide
  have mem : (1,4) ∈ added ts := List.mem_filter.mpr ⟨List.mem_map.mpr
    ⟨((1,4),4294967293,0),row.mpr ⟨_,rfl,rfl,by decide⟩,rfl⟩,by simp [unknown]⟩
  have reject : PC.program.allows (added ts) ≠ true := by
    intro ok
    rw [Selection.allows_nil ok DriverNoGrowPair.selection.off] at mem
    exact List.not_mem_nil mem
  exact ⟨rfl,DriverImageWalked.ofAbsent absent _ f,mem,Bool.eq_false_iff.mpr reject,
    fun h => reject h.growth.1⟩

#print axioms valid
#print axioms aliasRejected
end LinkReference.Equivalence.DriverPairGrowth.Controls
