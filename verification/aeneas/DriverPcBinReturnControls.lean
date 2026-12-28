import DriverPcBinReturn

/-! Perturb actual operands after marking. A rejected path is outside
the checked normal projection, not necessarily a Rust error. -/
open Aeneas Aeneas.Std
open DriverPcLast DriverPcFinalBin
open DriverPcMetadata (site absent)
open Control_bald_layout_bin
namespace DriverPcBinReturn
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

variable {seed : BaldStage.Addresses} {threads masks : Nat} {links : Nat → Nat → Bool}
  {force : Bool} {v : Stage} {b : Bin}

/-- Keep the stage and the projected options intact but set the
build-ID bit in the marked value itself. This changes the first test
after the shared mark and loses the certified return. -/
theorem changedMetadata (h : DriverPcSerial.Produced seed threads masks links force v) :
    finish (v.1,v.2.1,{v.2.2 with buildId := true}) = none := by
  have reject : accepts fn_bin_finish data_fn_bin_finish (markRows.dropLast ++ tailRows) 1022
      (bit "_1398" true :: (choices false false).tail) = false := by
    simp only [accepts,fn_bin_finish,book_append]
    decide +kernel
  have actual : answers site {absent with buildId := true} true false =
      some (bit "_1398" true :: (choices false false).tail) := by
    obtain ⟨a,c,d⟩ := returnsOK
    unfold answers
    rw [flags.1,flags.2.1,emptyPlans.1,properties,version,orderOK,a,c,d]
    rfl
  refine (invoke_eq DriverPcLast.resume _).trans ?_
  rw [h.tail.2.2.1]
  change resume site true false
    (.marked v.1.outsecs v.1.placements [] {absent with buildId := true}) = none
  rw [resume,actual,Option.bind_some,reject]
  rfl

/-- The two input indices address different arenas. A value assembled
with the same outsecs and origins but reversed placement slices cannot
be the result of this call. -/
theorem changedAssociation (h : DriverPcSerial.Produced seed threads masks links force v)
    (ret : finish v = some b) :
    finish v ≠ some {b with placements := b.placements.reverse} := by
  rw [ret]
  intro bad
  have rev : b.placements = b.placements.reverse :=
    congrArg Returned.placements (Option.some.inj bad)
  have arenas := (identify h ret).2.2.2.2
  have e := congrArg (fun xs : Placements => xs.map (·.val)) rev
  simp only [List.map_reverse,arenas] at e
  have lengths := congrArg (List.map List.length) e
  change [8,6] = [6,8] at lengths
  exact (by decide : ([8,6] : List Nat) ≠ [6,8]) lengths

#print axioms changedMetadata
#print axioms changedAssociation
end DriverPcBinReturn
