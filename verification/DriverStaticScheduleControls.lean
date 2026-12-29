import DriverStaticSchedule

namespace LinkReference.Equivalence.DriverStaticSchedule.Controls
open LinkRoutes DriverEmptyDynamic DriverAppliedJobs DriverJobJoin
open DriverProductionObserve.WriterShortcut

private def probe (serial : Bool) (eh : Option Nat) :
    Capture Unit Unit Nat Unit ByteArray Nat Unit :=
  ⟨⟨none,none,none,eh⟩,serial,⟨id,fun _ z => (.error 9,z.push 1),id⟩,()⟩

/-- A callback failure is still an error on the direct path. Neither
join can be used as a returned content image. -/
theorem projected (serial : Bool) (z : ByteArray) :
    contentResult (probe serial none) z = some (.error 9) ∧
    contentResult (probe serial (some 7)) z = none := by
  cases serial <;> exact ⟨rfl,rfl⟩

private def success (serial : Bool) : Capture Unit Unit Nat Unit ByteArray Nat Unit :=
  {probe serial none with calls := ⟨id,fun _ z => (.ok (),write z [(0,42)]),id⟩}

private def work : List Stores := [[(0,42)],[],[],[(1,7)],[]]
private def choices : List (Option Nat) :=
  [some 3,none,some 0,some 0,some 1,some 2,some 3,some 4]

/-- The table store can precede content. Neither the idle tick nor
arbitrary potential callback costs consume a synthetic store. -/
def interleaved (serial : Bool) (dyn unwind : Nat) :
    Schedule work (success serial) (zeros 2) where
  ticks := choices
  events := [(3,some (1,7)),(0,some (0,42)),(0,none),(1,none),(2,none),(3,none),(4,none)]
  result := ⟨#[42,7]⟩
  budget := ⟨(false,false),⟨1,dyn,unwind,1,0⟩,rfl,List.Perm.swap _ _ _⟩
  completed := rfl

/-- Both invisible zero stores complete at the barrier if given extra
ticks. The same ticks fail the budget on the direct path, including
when the other synthetic slot is empty. -/
theorem phantom (serial : Bool) (i : Nat) (slot : i = 1 ∨ i = 2) :
    let ws := ([[],[],[],[],[]] : List Stores).set i [(0,0)]
    let ts := [some i,some 0,some 1,some 2,some 3,some 4]
    applyJobs ws (zeros 1) ts =
      some ([(i,some (0,0)),(0,none),(1,none),(2,none),(3,none),(4,none)],zeros 1) ∧
    ¬ ∃ s : Schedule ws (probe serial none) (zeros 1), s.ticks = ts := by
  intro ws ts
  constructor
  · rcases slot with rfl | rfl <;> rfl
  rintro ⟨s,eq⟩
  obtain ⟨arms,n,ran,perm⟩ := s.budget
  have cut : scheduled (probe serial none) (zeros 1) = some (false,false) := rfl
  cases Option.some.inj (cut.symm.trans ran)
  rw [eq] at perm
  have count := perm.count_eq i
  rcases slot with rfl | rfl <;> simp [ts,tickets,List.count_replicate] at count

#print axioms projected
#print axioms interleaved
#print axioms phantom
end LinkReference.Equivalence.DriverStaticSchedule.Controls
