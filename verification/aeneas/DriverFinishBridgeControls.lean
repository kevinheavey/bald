import DriverFinishBridge
import ShardListsCases

namespace LinkReference.Equivalence.DriverFinishBridge.Controls

open bald_resolve_shard_state bald_resolve_shard_state.bald_args_diagnostics
open DriverProductionDuplicate DriverMergeErrorExtract

private def dup : ResolveError := ⟨"duplicate f at second.o", .Duplicate⟩
private def other : ResolveError := ⟨"another error", .Other⟩

private def clean := ShardListsCases.shard false [] [] (by simp)
private def dirty := { clean with errors := .from [dup] (by scalar_tac) }

private def rows (w : Bool) := [clean, if w then dirty else clean]
private def sortBack (_ : Bool) : Permute ResolveError := fun xs => ⟨xs.reverse, List.reverse_perm _⟩
private def call (start : List ResolveError) (extra : Option (List ResolveError)) (next : Option Nat) :=
  projectedBind sortBack (fun _ => start) rows errors (fun _ => extra) (fun _ => next)

/-- Only the winner changes. The two paths would continue with the
same binding, but one has reached a duplicate in its second shard. -/
theorem reached :
    (rows true)[1]? = some dirty ∧ kinds dirty = [true] ∧
    call [] (some []) (some 7) true = none ∧
    call [] (some []) (some 7) false = some 7 := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  exact failed sortBack (fun _ => []) rows (fun _ => some []) (fun _ => some 7)
    true (n := 1) (s := dirty) rfl (by exact List.Mem.head _)

/-- A global error, a later push, preflight failure and continuation
failure each prevent success even with two empty shards. -/
theorem exits :
    call [other] (some []) (some 7) false = none ∧
    call [] (some [other]) (some 7) false = none ∧
    call [] none (some 7) false = none ∧
    call [] (some []) none false = none := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Reversal distinguishes projecting the sorted payload from leaving
the bits in input order. Neither occurrence of dup may be dropped. -/
theorem reordered :
    let f := strict sortBack (fun _ => [dup]) rows (fun _ => some [other]) (fun _ => some 7)
    f.sort true [true, true, false] = [false, true, true] ∧
    resolve_finish (sortBack true) [dup] ((rows true).map errors) [other] =
      some (false, [other, dup, dup]) ∧
    checkErrors true (kinds dirty) = some () ∧ checkErrors false (kinds dirty) = none := by
  exact ⟨rfl, rfl, rfl, rfl⟩

#print axioms reached
#print axioms exits
#print axioms reordered

end LinkReference.Equivalence.DriverFinishBridge.Controls
