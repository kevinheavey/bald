import DriverPcCombine

namespace DriverPcCombine

/-- None denotes an exit from this projected path, not a rejected link.
A single live input, a COMMON definition, or a script plan suffices. -/
theorem rejects :
    run 7 9 3 none false [(0,1)] false [] = none ∧
    run 7 9 3 (some true) false [(1,2)] false [] = none ∧
    run 7 9 3 none false [] true [] = none ∧
    run 7 9 3 none true [] true [] = none ∧
    run 7 9 3 (some false) false [] false [()] = none ∧
    choose true false true = some ([],[]) ∧ choose true true true = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Even on an empty input list the names and shard loops are live.
A stale representative also fails the length assertion. -/
theorem inconsistent :
    finish_merge_dedup 7 9 3 62 [] {emptyDedup 16 with representatives := [1]} = none ∧
    finish_merge_dedup 7 9 3 62 []
      {emptyDedup 16 with names := [()], name_meta := [()], name_align := [1]} = none ∧
    finish_merge_dedup 7 9 3 62 []
      {emptyDedup 16 with shards := some [()] :: List.replicate 15 none} = none ∧
    skipAbsent 7 [none,some 1,none] = none ∧
    finish_merge_dedup 7 9 3 243 [] (emptyDedup 16) = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Do not manufacture a constant fragment flag on the return path. -/
theorem forwarded :
    bin_finish 7 9 3 (some (false,{emptyDedup 16 with many_merge_frags := true}))
      false [] false [] = some {emptyResult 7 9 3 with many_merge_frags := true} := by
  rfl

#print axioms rejects
#print axioms inconsistent
#print axioms forwarded
end DriverPcCombine
