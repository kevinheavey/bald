import DriverSharedDispatch

namespace DriverSharedDispatch.Examples
open LinkRoutes DriverJobJoin DriverAppliedJobs

/- Job 0 overwrites its own first byte. Job 2 runs in the middle.
Both empty jobs must return, the last after all stores have issued.
Cell 1 starts nonzero and has no owner. -/
private def family : List Stores := [[(0,1),(0,2)],[],[(2,3)],[]]
private def initial : ByteArray := ⟨#[9,42,8]⟩
private def ticks : List (Option Nat) :=
  [some 0,some 1,none,some 2,some 2,some 0,some 0,some 3]
private def events : List Event :=
  [(0,some (0,1)),(1,none),(2,some (2,3)),(2,none),(0,some (0,2)),(0,none),(3,none)]
private def image := visible initial events

private theorem ran : applyJobs family initial ticks = some (events,image) := by rfl

private theorem apart : LinkRoutes.Apart family := by
  simp [LinkRoutes.Apart,family]
  grind

theorem exampleTable :
    SharedWrites.Interleaves family [(0,1),(2,3),(0,2)] ∧
    published family initial = .ok [2,42,3] ∧
    SharedWrites.run initial.data.toList family.flatten = [2,42,3] ∧
    image.data[1]? = initial.data[1]? := by
  have fits : DriverFreshZeros.Bounded initial.size family := by
    simp [DriverFreshZeros.Bounded,initial,ByteArray.size,family]
    grind
  obtain ⟨table,_,_,free⟩ := publication ran fits apart
  have serial := runner ran apart (SharedWrites.in_turn family)
  have bytes : image.data.toList = [2,42,3] := by decide
  rw [bytes] at table serial
  refine ⟨(eventOrder ran).1,table,serial,free 1 ?_⟩
  simp [family]
  grind

/-- The weaker writer-only predicate accepts any value in the hole.
The extra clause in settled_exact is essential to identify the table. -/
theorem unconstrained (v : UInt8) :
    SharedWrites.Left family initial.data.toList [2,v,3] := by
  refine ⟨rfl,?_⟩
  intro t mt x mx
  simp only [family,List.mem_cons,List.not_mem_nil,or_false] at mt
  rcases mt with rfl | rfl | rfl | rfl
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at mx
    rcases mx with rfl | rfl <;> rfl
  · contradiction
  · cases mx with
    | head => rfl
    | tail _ h => contradiction
  · contradiction

/-- The last job has no stores. Dropping its return leaves the table
unchanged but cannot discharge the driver's barrier. -/
theorem missingReturn :
    stores events.dropLast = stores events ∧
    applyJobs family initial ticks.dropLast = none :=
  ⟨by decide,insufficient (i := 3) (w := []) rfl (by decide)⟩

/-- An ignored out-of-range update could otherwise look successful. -/
theorem outside :
    SharedWrites.run initial.data.toList [(3,7)] = initial.data.toList ∧
    ¬ DriverFreshZeros.Bounded initial.size [[(3,7)]] := by
  refine ⟨by decide,fun fits => ?_⟩
  have bad := fits _ List.mem_cons_self _ List.mem_cons_self
  exact (Nat.lt_irrefl 3) bad

private def conflict : List Stores := [[(0,1)],[(0,2)]]

/-- Overlapping jobs have legal orders with distinct results. -/
theorem race :
    ¬ LinkRoutes.Apart conflict ∧
    SharedWrites.Interleaves conflict [(0,1),(0,2)] ∧
    SharedWrites.Interleaves conflict [(0,2),(0,1)] ∧
    SharedWrites.run initial.data.toList [(0,1),(0,2)] ≠
      SharedWrites.run initial.data.toList [(0,2),(0,1)] := by
  refine ⟨by simp [LinkRoutes.Apart,conflict],SharedWrites.in_turn conflict,?_,by decide⟩
  exact .next (before := [[(0,1)]]) (.next (before := []) (.done (by simp)))

#print axioms exampleTable
#print axioms unconstrained
#print axioms missingReturn
#print axioms outside
#print axioms race
end DriverSharedDispatch.Examples
