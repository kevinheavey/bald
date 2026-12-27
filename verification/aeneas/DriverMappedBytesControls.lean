import DriverMappedBytes
import DriverMapSettledCases

namespace DriverMappedBytes.Controls
open DriverMapSettled DriverMapReturn DriverMapExtract DriverFreshZeros LinkRoutes
open DriverMapSettled.Cases (exampleFile ops contract computed)

/-- A real mapped buffer can only be shorter, never longer, than this
newly extended file. The Rust check itself accepts extra capacity. -/
theorem oversized {r : Request} (small : Small r) (sym : r.sym ≤ r.total)
    {disk mem : ByteArray} (file : Extension r.total disk) (over : r.total < mem.size) :
    ¬ AtZero disk mem ∧ project r (some mem) = some (.ok false false) ∧
    visible r mem = some (mem.extract 0 r.total) := by
  have ok := (success r small mem).mpr ⟨sym,over.le⟩
  refine ⟨fun h => (Nat.not_le.mpr over) (h.contained.trans file.length.le),ok,?_⟩
  rw [visible,ok,prefixView]
  rfl

theorem badTouch {mem : ByteArray} {ts : List Nat} {i : Nat}
    (bad : i ∈ ts) (past : mem.size ≤ i) (base : Nat) :
    mapped mem.size mem.size ts = none ∧
    (returned mem ts true).initial base mem.size = none := by
  have rejected : ts.all (· < mem.size) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact (Nat.not_lt.mpr past) (of_decide_eq_true (List.all_eq_true.mp h i bad))
  simp [mapped,rejected,DriverProductionExtent.File.initial,
    DriverProductionExtent.File.prepare,returned]

/-- Exercise both branches at an independently computed section plan.
The short result propagates through write_inner rather than furnishing
a usable initial buffer. -/
theorem exampleRun :
    let mem := zeros 4488
    let r := request exampleFile 4488
    run exampleFile DriverMapSettled.Cases.budget (ops .short) () = some (.mapError .tooShort) ∧
    (project r (some mem) >>= touches) = some [] ∧
    bytes (run exampleFile DriverMapSettled.Cases.budget (ops .live) ()) =
      mapped mem.size 4488 [] ∧
    (returned mem [] true).complete 4112 4488 [(0,1)] [(4487,2)] =
      some (write mem [(0,1),(4487,2)]) := by
  obtain ⟨n,size,_⟩ := smallSize _ (regular _ DriverMapSettled.Cases.budget)
  have len := computed size
  have ext : (ops .live).extend () n.val = some (zeros 4488) := by rw [len]; rfl
  obtain ⟨_,_,_,worker,view,_,finish⟩ :=
    DriverMappedBytes.whole size (contract .live) rfl ext (mem := zeros 4488) rfl rfl
  rw [len] at worker view finish
  exact ⟨DriverMapSettled.Cases.controls .short,worker,view,finish [(0,1)] [(4487,2)]⟩

#guard (mapped 7 8 []).isNone
#guard (mapped 9 8 [8]).isSome
#guard (mapped 8 8 [8]).isNone
#guard ((returned (zeros 8) [8] true).complete 4 8 [] []).isNone
#guard ((returned (zeros 8) [7] false).complete 4 8 [] []).isNone

#print axioms oversized
#print axioms badTouch
#print axioms exampleRun
end DriverMappedBytes.Controls
